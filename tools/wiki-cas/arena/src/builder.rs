//! Canonical arena construction.

use std::collections::BTreeMap;

use crate::arena::{Arena, ArenaError, Decl, ImportId, Level, Link, Ref, Row, canonicalize};

/// Builds an arena bottom-up with full hash-consing.
///
/// Rows may be added in any order; [`ArenaBuilder::finish`] keeps what is reachable from the
/// root and puts it in canonical order, so the same term always gives the same bytes. Binder
/// names and binder info never enter the builder, so alpha-equivalent terms are equal.
#[derive(Debug, Default)]
pub struct ArenaBuilder {
    imports: Vec<Link>,
    import_ids: BTreeMap<Link, ImportId>,
    rows: Vec<Row>,
    row_ids: BTreeMap<Row, Ref>,
}

impl ArenaBuilder {
    /// An empty builder.
    pub fn new() -> Self {
        Self::default()
    }

    /// `bvar index`.
    pub fn bvar(&mut self, index: u32) -> Ref {
        self.push(Row::BVar(index))
    }

    /// `sort level`.
    pub fn sort(&mut self, level: Level) -> Ref {
        self.push(Row::Sort(level))
    }

    /// The constant declared by the declaration arena `decl`, at `levels`.
    pub fn constant(&mut self, decl: Link, levels: Vec<Level>) -> Ref {
        let next = ImportId::at(self.imports.len()).expect("fewer than 2^32 imports");
        let id = *self.import_ids.entry(decl).or_insert_with(|| {
            self.imports.push(decl);
            next
        });
        self.push(Row::Const(id, levels))
    }

    /// `f a`.
    pub fn app(&mut self, f: Ref, a: Ref) -> Ref {
        self.push(Row::App(self.own(f), self.own(a)))
    }

    /// `fun (_ : ty) => body`.
    pub fn lam(&mut self, ty: Ref, body: Ref) -> Ref {
        self.push(Row::Lam(self.own(ty), self.own(body)))
    }

    /// `(_ : ty) -> body`.
    pub fn pi(&mut self, ty: Ref, body: Ref) -> Ref {
        self.push(Row::Pi(self.own(ty), self.own(body)))
    }

    /// The canonical arena of the term at `root`.
    pub fn finish(&self, root: Ref, decl: Option<Decl>) -> Result<Arena, ArenaError> {
        self.finish_with_map(root, decl).map(|(arena, _)| arena)
    }

    /// The canonical arena of the term at `root`, and the canonical Ref of each builder Ref
    /// reachable from it (indexed by builder Ref - 1), for carrying aliases over.
    pub fn finish_with_map(
        &self,
        root: Ref,
        decl: Option<Decl>,
    ) -> Result<(Arena, Vec<Option<Ref>>), ArenaError> {
        let root = self.own(root);
        let (imports, rows, root, map) = canonicalize(&self.imports, &self.rows, root);
        Ok((Arena::from_parts(imports, rows, root, decl)?, map))
    }

    fn own(&self, r: Ref) -> Ref {
        assert!(
            r.index() < self.rows.len(),
            "{r:?} was not made by this builder"
        );
        r
    }

    fn push(&mut self, row: Row) -> Ref {
        if let Some(id) = self.row_ids.get(&row) {
            return *id;
        }
        let id = Ref::at(self.rows.len()).expect("fewer than 2^32 rows");
        self.rows.push(row.clone());
        self.row_ids.insert(row, id);
        id
    }
}

/// A term as a tree, for building small arenas directly. Binders carry no names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// De Bruijn index.
    BVar(u32),
    /// A sort.
    Sort(Level),
    /// The constant declared by a declaration arena, at some levels.
    Const(Link, Vec<Level>),
    /// Application.
    App(Box<Term>, Box<Term>),
    /// Lambda: binder type, body.
    Lam(Box<Term>, Box<Term>),
    /// Pi: binder type, body.
    Pi(Box<Term>, Box<Term>),
}

impl Term {
    /// `f a`.
    pub fn app(f: Term, a: Term) -> Term {
        Term::App(Box::new(f), Box::new(a))
    }

    /// `fun (_ : ty) => body`.
    pub fn lam(ty: Term, body: Term) -> Term {
        Term::Lam(Box::new(ty), Box::new(body))
    }

    /// `(_ : ty) -> body`.
    pub fn pi(ty: Term, body: Term) -> Term {
        Term::Pi(Box::new(ty), Box::new(body))
    }

    /// Add this term to `builder` (iteratively, children left to right) and return its Ref.
    pub fn add_to(&self, builder: &mut ArenaBuilder) -> Ref {
        let mut stack = vec![(self, false)];
        let mut done: Vec<Ref> = Vec::new();
        while let Some((term, expanded)) = stack.pop() {
            let pair = match term {
                Term::App(a, b) | Term::Lam(a, b) | Term::Pi(a, b) => Some((a, b)),
                _ => None,
            };
            if let (Some((a, b)), false) = (pair, expanded) {
                stack.extend([(term, true), (&**b, false), (&**a, false)]);
                continue;
            }
            let r = match term {
                Term::BVar(i) => builder.bvar(*i),
                Term::Sort(level) => builder.sort(level.clone()),
                Term::Const(decl, levels) => builder.constant(*decl, levels.clone()),
                Term::App(..) | Term::Lam(..) | Term::Pi(..) => {
                    let b = done.pop().expect("right child built");
                    let a = done.pop().expect("left child built");
                    match term {
                        Term::App(..) => builder.app(a, b),
                        Term::Lam(..) => builder.lam(a, b),
                        _ => builder.pi(a, b),
                    }
                }
            };
            done.push(r);
        }
        done.pop().expect("the term is built")
    }

    /// The canonical arena of this term.
    pub fn arena(&self, decl: Option<Decl>) -> Result<Arena, ArenaError> {
        let mut builder = ArenaBuilder::new();
        let root = self.add_to(&mut builder);
        builder.finish(root, decl)
    }
}
