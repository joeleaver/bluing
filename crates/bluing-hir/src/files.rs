use bluing_base::FileId;
use bluing_syntax::ra_ap_syntax::ast;

use crate::hir::Loc;
use crate::{Name, VfsPath};

/// Every source file loaded during a compilation.
#[derive(Default)]
pub struct Files {
    files: Vec<FileData>,
}

pub struct FileData {
    pub path: VfsPath,
    pub text: String,
    pub tree: ast::SourceFile,
    /// For generated source, where it came from.
    pub origin: Option<Expansion>,
}

/// Where a file of generated source (a derive's impl) came from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expansion {
    /// The derived trait.
    pub derive: Name,
    /// The derive's name in its attribute, where problems in the generated
    /// code are reported.
    pub site: Loc,
    /// The item the derive is on, after its attributes.
    pub item: Loc,
}

impl Files {
    /// The id the next added file will get.
    pub(crate) fn next_id(&self) -> FileId {
        FileId(u32::try_from(self.files.len()).expect("more than u32::MAX files"))
    }

    pub(crate) fn add(&mut self, data: FileData) -> FileId {
        let id = self.next_id();
        self.files.push(data);
        id
    }

    pub fn get(&self, id: FileId) -> &FileData {
        &self.files[id.0 as usize]
    }

    pub fn iter(&self) -> impl Iterator<Item = (FileId, &FileData)> {
        (0u32..).map(FileId).zip(&self.files)
    }
}
