//! Expressions: each HIR expression's own THIR, before its adjustments.

use bluing_hir::DefId;
use bluing_hir::body::{
    ArithOp, BinaryOp, Expr as HirExpr, ExprId as HirExprId, Literal, PathExpr,
    UnaryOp as HirUnaryOp,
};
use bluing_hir::hir::Fields;
use bluing_hir::resolve::{FieldOwner, Res, SelfTyOf};
use bluing_ty::layout;
use bluing_ty::ty::{AdtId, CallableId, Mutability, Region, Ty, TyKind};
use bluing_typeck::{AssocValue, CastKind, PointerCoercion};

use super::Builder;
use crate::mir::ConstDef;
use crate::scope::{Scope, ScopeNode};
use crate::thir::{AdtExpr, BorrowKind, ExprId, ExprKind, FieldExpr, FruInfo, UnaryOp};

impl Builder<'_, '_> {
    /// The THIR of `hir`: its own expression, its adjustments, and its
    /// scopes.
    pub(super) fn mirror_expr(&mut self, hir: HirExprId) -> ExprId {
        let kind = self.mirror_unadjusted(hir);
        let ty = self.results.expr_tys[hir];
        let mut expr = self.expr_for(hir, kind, ty);
        if let Some(adjustment) = self.results.adjustments.get(hir) {
            expr = self.apply_adjustment(hir, expr, adjustment);
        }
        self.wrap_in_scopes(ScopeNode::Expr(hir), expr)
    }

    fn mirror_all(&mut self, exprs: &[HirExprId]) -> Vec<ExprId> {
        exprs.iter().map(|&expr| self.mirror_expr(expr)).collect()
    }

    fn mirror_unadjusted(&mut self, hir: HirExprId) -> ExprKind {
        let body = self.body;
        match &body.exprs[hir] {
            HirExpr::Missing => unreachable!("THIR is only built for bodies without errors"),
            HirExpr::Literal(lit) => ExprKind::Literal {
                lit: lit.clone(),
                neg: false,
            },
            HirExpr::Path(PathExpr::Local(local)) => ExprKind::VarRef { local: *local },
            HirExpr::Path(PathExpr::Item(path)) => self.mirror_path(hir, path),
            HirExpr::Block(_) => ExprKind::Block {
                block: self.mirror_block(hir),
            },
            HirExpr::If {
                condition,
                then_branch,
                else_branch,
            } => ExprKind::If {
                then_scope: Scope {
                    node: ScopeNode::Expr(*then_branch),
                    data: crate::scope::ScopeData::IfThenRescope,
                },
                condition: self.mirror_expr(*condition),
                then_branch: self.mirror_expr(*then_branch),
                else_branch: else_branch.map(|e| self.mirror_expr(e)),
            },
            HirExpr::Let { pat, scrutinee } => ExprKind::Let {
                expr: self.mirror_expr(*scrutinee),
                pat: Box::new(self.pat_top(*pat)),
            },
            HirExpr::Match { scrutinee, arms } => ExprKind::Match {
                scrutinee: self.mirror_expr(*scrutinee),
                arms: self.mirror_arms(hir, arms),
            },
            HirExpr::Loop {
                body: loop_body, ..
            } => {
                let block = self.mirror_block(*loop_body);
                let ty = self.results.expr_tys[*loop_body];
                let body_expr = self.expr_for(*loop_body, ExprKind::Block { block }, ty);
                ExprKind::Loop {
                    body: self.push(body_expr),
                }
            }
            HirExpr::Break { target, value } => ExprKind::Break {
                label: self.target_scope(*target),
                value: value.map(|v| self.mirror_expr(v)),
            },
            HirExpr::Continue { target } => ExprKind::Continue {
                label: self.target_scope(*target),
            },
            HirExpr::Return(value) => ExprKind::Return {
                value: value.map(|v| self.mirror_expr(v)),
            },
            HirExpr::Call { callee, args } => self.mirror_call(*callee, args),
            HirExpr::MethodCall { receiver, args, .. } => {
                let method = self.results.method_calls[hir];
                let substs = self.results.call_substs[hir];
                let fun = self.fn_item(hir, method, substs);
                let mut all = vec![self.mirror_expr(*receiver)];
                all.extend(self.mirror_all(args));
                ExprKind::Call {
                    fun,
                    args: all,
                    from_hir_call: false,
                }
            }
            HirExpr::Field { base, .. } => ExprKind::Field {
                lhs: self.mirror_expr(*base),
                index: self.results.field_indices[hir],
            },
            HirExpr::Struct { fields, base, .. } => self.mirror_struct(hir, fields, *base),
            HirExpr::Tuple(elements) => ExprKind::Tuple {
                fields: self.mirror_all(elements),
            },
            HirExpr::Array(elements) => ExprKind::Array {
                fields: self.mirror_all(elements),
            },
            HirExpr::Repeat { value, .. } => {
                let TyKind::Array(_, count) = self.cx.interner.kind(self.results.expr_tys[hir])
                else {
                    unreachable!("a repeat expression is an array")
                };
                let count = *count;
                ExprKind::Repeat {
                    value: self.mirror_expr(*value),
                    count,
                }
            }
            HirExpr::Index { base, index } => match self.results.overloaded.get(hir) {
                Some(&(method, substs)) => {
                    let args = vec![self.mirror_expr(*base), self.mirror_expr(*index)];
                    self.overloaded_place(hir, method, substs, args, "index_mut", "index_mut")
                }
                None => ExprKind::Index {
                    lhs: self.mirror_expr(*base),
                    index: self.mirror_expr(*index),
                },
            },
            HirExpr::Ref { mutable, expr } => ExprKind::Borrow {
                kind: if *mutable {
                    BorrowKind::Mut { two_phase: false }
                } else {
                    BorrowKind::Shared
                },
                arg: self.mirror_expr(*expr),
            },
            HirExpr::Cast { expr, .. } => self.mirror_cast(hir, *expr),
            HirExpr::Unary { op, expr } => self.mirror_unary(hir, *op, *expr),
            HirExpr::Binary { op, lhs, rhs } => {
                if let BinaryOp::Logic(op) = op {
                    return ExprKind::LogicalOp {
                        op: *op,
                        lhs: self.mirror_expr(*lhs),
                        rhs: self.mirror_expr(*rhs),
                    };
                }
                let args = [self.mirror_expr(*lhs), self.mirror_expr(*rhs)];
                if let Some(&(method, substs)) = self.results.overloaded.get(hir) {
                    return self.overloaded_call(hir, method, substs, args.to_vec());
                }
                let [lhs, rhs] = args;
                match op {
                    BinaryOp::Arith(op) => ExprKind::Binary { op: *op, lhs, rhs },
                    BinaryOp::Cmp(op) => ExprKind::Compare { op: *op, lhs, rhs },
                    BinaryOp::Logic(_) => unreachable!("handled above"),
                }
            }
            HirExpr::Assign { lhs, rhs } => ExprKind::Assign {
                lhs: self.mirror_expr(*lhs),
                rhs: self.mirror_expr(*rhs),
            },
            HirExpr::CompoundAssign { op, lhs, rhs } => {
                let (lhs, rhs) = (self.mirror_expr(*lhs), self.mirror_expr(*rhs));
                match self.results.overloaded.get(hir) {
                    Some(&(method, substs)) => {
                        self.overloaded_call(hir, method, substs, vec![lhs, rhs])
                    }
                    None => ExprKind::AssignOp { op: *op, lhs, rhs },
                }
            }
        }
    }

    /// An `as` cast: a coercion is a use of the coerced value, a reference
    /// to an array cast to a pointer to its element a pointer coercion,
    /// and a unit variant cast to an integer its discriminant, converted.
    fn mirror_cast(&mut self, hir: HirExprId, source: HirExprId) -> ExprKind {
        match self.results.casts[hir] {
            CastKind::Coercion => ExprKind::Use {
                source: self.mirror_expr(source),
            },
            CastKind::ArrayPtr => ExprKind::PointerCoercion {
                cast: PointerCoercion::ArrayToPointer,
                source: self.mirror_expr(source),
                is_from_as_cast: true,
            },
            CastKind::Enum if let Some(variant) = self.unit_variant_value(source) => {
                // As rustc: the written discriminant the variant's counts
                // from, as a constant (so evaluating it needs no layout of
                // the enum, which may need it), plus the offset from it.
                let (explicit, offset) = self.cx.discriminant_def_for_variant(variant);
                let isize = self.cx.discr_ty();
                let mask = (1u128 << layout::POINTER_BITS) - 1;
                let bits = u128::from(offset) & mask;
                let offset = self.expr_for(hir, ExprKind::NonHirLiteral { bits }, isize);
                let offset = self.push(offset);
                let source = match explicit {
                    Some(anon) => {
                        let TyKind::Adt(_, substs) =
                            *self.cx.interner.kind(self.results.expr_tys[source])
                        else {
                            unreachable!("a variant's value is of its enum");
                        };
                        let def = ConstDef::Anon(anon);
                        let base = self.expr_for(hir, ExprKind::NamedConst { def, substs }, isize);
                        let lhs = self.push(base);
                        let kind = ExprKind::Binary {
                            op: ArithOp::Add,
                            lhs,
                            rhs: offset,
                        };
                        let sum = self.expr_for(hir, kind, isize);
                        self.push(sum)
                    }
                    None => offset,
                };
                ExprKind::Cast { source }
            }
            _ => ExprKind::Cast {
                source: self.mirror_expr(source),
            },
        }
    }

    /// The unit variant `expr` is a path to, if it is one.
    fn unit_variant_value(&self, expr: HirExprId) -> Option<bluing_hir::VariantId> {
        let HirExpr::Path(PathExpr::Item(path)) = &self.body.exprs[expr] else {
            return None;
        };
        let variant = match self.results.assoc_values.get(expr) {
            Some(AssocValue::Variant(id)) => *id,
            Some(_) => return None,
            None => match self.body.path_res(path)?.base {
                Res::Def(DefId::Variant(id)) => id,
                _ => return None,
            },
        };
        matches!(self.cx.hir.variants[variant].fields, Fields::Unit).then_some(variant)
    }

    /// The scope `break` and `continue` name: the loop's, or the labeled
    /// block's.
    fn target_scope(&self, target: bluing_hir::body::BreakTarget) -> Scope {
        let expr = self.body.break_targets[target.0 as usize];
        match self.body.exprs[expr] {
            HirExpr::Block(_) => Scope::node(ScopeNode::Block(expr)),
            _ => Scope::node(ScopeNode::Expr(expr)),
        }
    }

    fn mirror_path(&mut self, hir: HirExprId, path: &bluing_hir::hir::Path) -> ExprKind {
        let ty = self.results.expr_tys[hir];
        // A constructor or function used as a value is a function item; a
        // unit struct or variant is its value.
        let as_value = |builder: &mut Self| match builder.cx.interner.kind(ty).clone() {
            TyKind::FnDef(..) => ExprKind::ZstLiteral,
            TyKind::Adt(adt, substs) => {
                let variant = match adt {
                    AdtId::Enum(_) => Some(builder.unit_variant(hir, path)),
                    AdtId::Struct(_) => None,
                };
                ExprKind::Adt(Box::new(AdtExpr {
                    adt,
                    variant,
                    substs,
                    fields: Vec::new(),
                    base: None,
                }))
            }
            other => unreachable!("a constructor path of type {other:?}"),
        };
        if let Some(value) = self.results.assoc_values.get(hir) {
            return match *value {
                AssocValue::Fn(_) | AssocValue::Variant(_) => as_value(self),
                AssocValue::Const(id) => ExprKind::NamedConst {
                    def: ConstDef::Item(id),
                    substs: self.results.call_substs[hir],
                },
            };
        }
        let res = self
            .body
            .path_res(path)
            .expect("type checking resolved the path");
        match res.base {
            Res::Def(DefId::Fn(_) | DefId::Struct(_) | DefId::Variant(_))
            | Res::SelfTy(SelfTyOf::Impl(_)) => as_value(self),
            Res::Def(DefId::Const(id)) => ExprKind::NamedConst {
                def: ConstDef::Item(id),
                substs: self.cx.interner.substs(Vec::new()),
            },
            Res::Def(DefId::Static(id)) => {
                let is_mut = self.cx.hir.statics[id].is_mut;
                let pointer = if is_mut {
                    TyKind::RawPtr(ty, Mutability::Mut)
                } else {
                    TyKind::Ref(Region::Erased, ty, Mutability::Not)
                };
                let pointer = self.cx.interner.intern(pointer);
                let static_ref = self.expr_for(hir, ExprKind::StaticRef { id }, pointer);
                ExprKind::Deref {
                    arg: self.push(static_ref),
                }
            }
            Res::GenericParam(param) => ExprKind::ConstParam { param },
            other => unreachable!("a value path resolved to {other:?}"),
        }
    }

    /// The unit variant a path of an enum type names.
    fn unit_variant(&self, hir: HirExprId, path: &bluing_hir::hir::Path) -> bluing_hir::VariantId {
        if let Some(AssocValue::Variant(id)) = self.results.assoc_values.get(hir) {
            return *id;
        }
        match self.body.path_res(path).map(|res| res.base) {
            Some(Res::Def(DefId::Variant(id))) => id,
            other => unreachable!("an enum value path resolved to {other:?}"),
        }
    }

    fn mirror_call(&mut self, callee: HirExprId, args: &[HirExprId]) -> ExprKind {
        // A call of a tuple struct or variant constructor builds the value.
        if let TyKind::FnDef(callable, substs) =
            self.cx.interner.kind(self.results.expr_tys[callee]).clone()
        {
            let (adt, variant) = match callable {
                CallableId::StructCtor(id) => (AdtId::Struct(id), None),
                CallableId::VariantCtor(id) => {
                    (AdtId::Enum(self.cx.hir.variants[id].parent), Some(id))
                }
                CallableId::Fn(_) => {
                    let fun = self.mirror_expr(callee);
                    return ExprKind::Call {
                        fun,
                        args: self.mirror_all(args),
                        from_hir_call: true,
                    };
                }
            };
            let fields = self
                .mirror_all(args)
                .into_iter()
                .enumerate()
                .map(|(index, expr)| FieldExpr { index, expr })
                .collect();
            return ExprKind::Adt(Box::new(AdtExpr {
                adt,
                variant,
                substs,
                fields,
                base: None,
            }));
        }
        ExprKind::Call {
            fun: self.mirror_expr(callee),
            args: self.mirror_all(args),
            from_hir_call: true,
        }
    }

    fn mirror_struct(
        &mut self,
        hir: HirExprId,
        fields: &[bluing_hir::body::FieldInit],
        base: Option<HirExprId>,
    ) -> ExprKind {
        let owner = self.results.struct_owners[hir];
        let TyKind::Adt(adt, substs) = self.cx.interner.kind(self.results.expr_tys[hir]).clone()
        else {
            unreachable!("a struct literal builds a struct or variant")
        };
        let variant = match owner {
            FieldOwner::Variant(id) => Some(id),
            FieldOwner::Struct(_) => None,
        };
        let fields = fields
            .iter()
            .map(|field| FieldExpr {
                index: self.field_index(owner, &field.name),
                expr: self.mirror_expr(field.value),
            })
            .collect();
        let base = base.map(|base| FruInfo {
            base: self.mirror_expr(base),
            field_tys: self.results.fru_field_tys[hir].clone(),
        });
        ExprKind::Adt(Box::new(AdtExpr {
            adt,
            variant,
            substs,
            fields,
            base,
        }))
    }

    fn mirror_unary(&mut self, hir: HirExprId, op: HirUnaryOp, operand: HirExprId) -> ExprKind {
        let overloaded = self.results.overloaded.get(hir).copied();
        match (op, overloaded) {
            (HirUnaryOp::Deref, Some((method, substs))) => {
                let arg = self.mirror_expr(operand);
                self.overloaded_place(hir, method, substs, vec![arg], "deref_mut", "deref_mut")
            }
            (HirUnaryOp::Deref, None) => ExprKind::Deref {
                arg: self.mirror_expr(operand),
            },
            (_, Some((method, substs))) => {
                let arg = self.mirror_expr(operand);
                self.overloaded_call(hir, method, substs, vec![arg])
            }
            (HirUnaryOp::Neg, None) => {
                // `-literal` is a negative literal.
                if let HirExpr::Literal(lit) = &self.body.exprs[operand]
                    && self.results.adjustments.get(operand).is_none()
                    && !matches!(lit, Literal::Str(_) | Literal::ByteStr(_))
                {
                    return ExprKind::Literal {
                        lit: lit.clone(),
                        neg: true,
                    };
                }
                ExprKind::Unary {
                    op: UnaryOp::Neg,
                    arg: self.mirror_expr(operand),
                }
            }
            (HirUnaryOp::Not, None) => ExprKind::Unary {
                op: UnaryOp::Not,
                arg: self.mirror_expr(operand),
            },
        }
    }

    /// A call of an operator's trait method.
    fn overloaded_call(
        &mut self,
        hir: HirExprId,
        method: bluing_hir::FnId,
        substs: bluing_ty::ty::Substs,
        args: Vec<ExprId>,
    ) -> ExprKind {
        let fun = self.fn_item(hir, method, substs);
        ExprKind::Call {
            fun,
            args,
            from_hir_call: false,
        }
    }

    /// `*Trait::method(&base, ..)`: overloaded indexing and dereferencing,
    /// whose methods return a reference to the place (mutable for the
    /// `mutable_lang` trait's `mutable_method`).
    fn overloaded_place(
        &mut self,
        hir: HirExprId,
        method: bluing_hir::FnId,
        substs: bluing_ty::ty::Substs,
        args: Vec<ExprId>,
        mutable_lang: &str,
        mutable_method: &str,
    ) -> ExprKind {
        let mutability = if method == self.lang_method(mutable_lang, mutable_method) {
            Mutability::Mut
        } else {
            Mutability::Not
        };
        let place_ty = self.results.expr_tys[hir];
        let ref_ty: Ty = self
            .cx
            .interner
            .intern(TyKind::Ref(Region::Erased, place_ty, mutability));
        let call = self.overloaded_call(hir, method, substs, args);
        let call = self.expr_for(hir, call, ref_ty);
        ExprKind::Deref {
            arg: self.push(call),
        }
    }
}
