//! The closure walker: every block reachable from a root through typed links, each fetched
//! once, hash-checked, decoded, and checked against what every link to it expects.

use std::collections::{BTreeMap, BTreeSet};

use covalence_cas_trait::{Get, Put};

use crate::link::Link;
use crate::records::{BlockKind, Edge, Expect, Record, SnapshotV1};
use crate::store::{GetError, Store};

/// Explicit work limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Budget {
    /// Most blocks to fetch (failed fetches count).
    pub max_blocks: usize,
    /// Most verified bytes to accept.
    pub max_bytes: u64,
}

/// A block the closure cannot use, and the block that linked it.
#[derive(Debug)]
pub struct Problem {
    /// The linking block, or `None` for the root.
    pub parent: Option<Link>,
    /// The failure: [`GetError::fault`] tells missing, corrupt, malformed and wrong-type blocks
    /// apart. A block that is valid but linked with another expectation is a
    /// [`GetError::WrongType`] for that link.
    pub error: GetError,
}

/// The result of a walk.
#[derive(Debug)]
pub struct Walk {
    /// The root.
    pub root: Link,
    /// Every verified block reached, with its kind.
    pub blocks: BTreeMap<Link, BlockKind>,
    /// Their total size.
    pub bytes: u64,
    /// Links to other profiles' blocks (the import receipt's source index and tree): named, not
    /// fetched.
    pub external: BTreeSet<Link>,
    /// Blocks that are missing, corrupt, malformed or of the wrong type.
    pub problems: Vec<Problem>,
    /// Links not followed because the budget ran out.
    pub frontier: BTreeSet<Edge>,
}

impl Walk {
    /// No problems and nothing left unvisited.
    pub fn is_complete(&self) -> bool {
        self.problems.is_empty() && self.frontier.is_empty()
    }

    /// The closure's links (for staging the closure, or for a browser to fetch).
    pub fn links(&self) -> BTreeSet<Link> {
        self.blocks.keys().copied().collect()
    }
}

/// Walk everything reachable from `root` within `budget`.
pub fn walk<C: Get + Put>(store: &Store<C>, root: Edge, budget: Budget) -> Walk {
    let mut walk = Walk {
        root: root.link,
        blocks: BTreeMap::new(),
        bytes: 0,
        external: BTreeSet::new(),
        problems: Vec::new(),
        frontier: BTreeSet::new(),
    };
    let mut failed = BTreeSet::new();
    let mut deferred = BTreeSet::new();
    let mut fetched = 0;
    let mut stack = vec![(root, None)];
    while let Some((edge, parent)) = stack.pop() {
        if edge.expect == Expect::External {
            walk.external.insert(edge.link);
            continue;
        }
        if let Some(kind) = walk.blocks.get(&edge.link) {
            if !edge.expect.admits(kind) {
                walk.problems.push(Problem {
                    parent,
                    error: GetError::WrongType {
                        link: edge.link,
                        expected: edge.expect,
                        actual: kind.clone(),
                    },
                });
            }
            continue;
        }
        if failed.contains(&edge.link) {
            continue;
        }
        if deferred.contains(&edge.link)
            || fetched >= budget.max_blocks
            || walk.bytes >= budget.max_bytes
        {
            walk.frontier.insert(edge);
            continue;
        }
        fetched += 1;
        match store.get_shape(&edge.link) {
            Ok((size, shape)) => {
                if walk.bytes + size > budget.max_bytes {
                    deferred.insert(edge.link);
                    walk.frontier.insert(edge);
                    continue;
                }
                walk.bytes += size;
                if !edge.expect.admits(&shape.kind) {
                    walk.problems.push(Problem {
                        parent,
                        error: GetError::WrongType {
                            link: edge.link,
                            expected: edge.expect,
                            actual: shape.kind.clone(),
                        },
                    });
                }
                stack.extend(
                    shape
                        .edges
                        .iter()
                        .rev()
                        .map(|child| (*child, Some(edge.link))),
                );
                walk.blocks.insert(edge.link, shape.kind);
            }
            Err(error) => {
                failed.insert(edge.link);
                walk.problems.push(Problem { parent, error });
            }
        }
    }
    walk
}

/// Walk a snapshot's closure.
pub fn walk_snapshot<C: Get + Put>(store: &Store<C>, snapshot: Link, budget: Budget) -> Walk {
    walk(
        store,
        Edge {
            link: snapshot,
            expect: Expect::Record(SnapshotV1::TYPE),
        },
        budget,
    )
}
