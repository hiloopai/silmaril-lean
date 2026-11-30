module

/-!
# Tree Borrows (PLDI 2025), one-byte permission semantics

Villani, Hostert, Dreyer, and Jung, *Tree Borrows*, §§2–3, Figs. 1–2,
<https://doi.org/10.1145/3735592>. The
[authors' PDF](https://research.ralfj.de/papers/2025-pldi-tree-borrows.pdf) has SHA-256
`2b804f5cd0a7855d603e5b8e19627d601f29307976cee1a765f52d9610077d80`.
The [archived Coq source](https://zenodo.org/records/15002703), `coq_artifact.zip`, has SHA-256
`13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`. Source names
below refer to `coq_artifact/simuliris/theories/tree_borrows/`.

A tag is represented by its path from the root. The tree stores the effective permission
at one byte for each tag, including the lazy default when Coq's location map has no entry.
The initialization flag tracks use by the tag, independently of the contents of memory.
A pre-existing lazy permission can already reflect foreign accesses. `none` denotes
failure of the permission check. Tree operations additionally check that the access tag
exists, as in the premises of `bor_step`.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25

abbrev Tag := List Nat
abbrev CallId := Nat

inductive Access where
  | read
  | write
  deriving DecidableEq, Repr

/-- Relatedness of the accessing tag to the node being updated
(`rel_dec tr access_tag node_tag` in `bor_semantics.v`). -/
inductive Relation where
  | self
  | descendant (immediate : Bool)
  | ancestor (immediate : Bool)
  | cousin
  deriving DecidableEq, Repr

@[expose] def Relation.isLocal : Relation → Bool
  | .self | .descendant _ => true
  | .ancestor _ | .cousin => false

/-- The archive's `OnlyNonChildren` skips strict descendants of the access tag.
These see the access as coming from an ancestor. -/
@[expose] def Relation.isFromAncestor : Relation → Bool
  | .ancestor _ => true
  | _ => false

@[expose] def accessRelation (node via : Tag) : Relation :=
  if node = via then .self
  else if node.isPrefixOf via then .descendant (via.length == node.length + 1)
  else if via.isPrefixOf node then .ancestor (node.length == via.length + 1)
  else .cousin

inductive Permission where
  | reserved (conflicted : Bool)
  | reservedIM
  | active
  | frozen
  | disabled
  deriving DecidableEq, Repr

inductive InitStatus where
  | lazy
  | initialized
  deriving DecidableEq, Repr

structure LazyPermission where
  init : InitStatus
  permission : Permission
  deriving DecidableEq, Repr

/-- The archive's `lazy_perm_wf` (`defs.v`). -/
@[expose] def LazyPermission.WellFormed (p : LazyPermission) : Prop :=
  p.permission = .active → p.init = .initialized

inductive Strength where
  | weak
  | strong
  deriving DecidableEq, Repr

structure Protector where
  call : CallId
  strength : Strength
  deriving DecidableEq, Repr

/-- Ordinary access checks use either strength whenever the owning call is active. -/
@[expose] def protectorActive (calls : List CallId) : Option Protector → Bool
  | none => false
  | some p => calls.contains p.call

@[expose] def strongProtectorActive (calls : List CallId) : Option Protector → Bool
  | some ⟨call, .strong⟩ => calls.contains call
  | _ => false

/-- `apply_access_perm_inner` (`bor_semantics.v`).
The archive calls Unique `Active`. It sends a protected Active foreign read to Disabled,
leaving the initialization-sensitive UB check to `applyAccessPerm`. -/
@[expose] def applyAccessPermInner (kind : Access) (rel : Relation) (isProtected : Bool)
    (permission : Permission) : Option Permission :=
  match kind, rel.isLocal with
  | .read, false =>
      match permission with
      | .reserved false => some (.reserved isProtected)
      | .active => some (if isProtected then .disabled else .frozen)
      | _ => some permission
  | .write, false =>
      match permission with
      | .reservedIM => some (if isProtected then .disabled else .reservedIM)
      | _ => some .disabled
  | .read, true =>
      match permission with
      | .disabled => none
      | _ => some permission
  | .write, true =>
      match permission with
      | .reserved true => if isProtected then none else some .active
      | .reserved false | .reservedIM | .active => some .active
      | .frozen | .disabled => none

/-- `requires_init` joined with the previous status. -/
@[expose] def afterAccessInit (rel : Relation) (init : InitStatus) : InitStatus :=
  if rel.isLocal then .initialized else init

/-- `apply_access_perm` (`bor_semantics.v`). Local accesses initialize the permission.
An active protector rejects any resulting initialized Disabled permission. -/
@[expose] def applyAccessPerm (kind : Access) (rel : Relation) (isProtected : Bool)
    (old : LazyPermission) : Option LazyPermission := do
  let permission ← applyAccessPermInner kind rel isProtected old.permission
  let init := afterAccessInit rel old.init
  if isProtected && init == .initialized && permission == .disabled then none
  else some ⟨init, permission⟩

structure Node where
  tag : Tag
  protector : Option Protector
  perm : LazyPermission
  deriving DecidableEq, Repr

/-- A flat enumeration of nodes. Paths encode the tree, and clients can maintain a
unique, prefix-closed enumeration by starting from `Tree.initial` and using `Tree.retag`. -/
abbrev Tree := List Node

@[expose] def Tree.initial : Tree :=
  [⟨[], none, ⟨.initialized, .active⟩⟩]

@[expose] def Tree.containsTag (tree : Tree) (tag : Tag) : Bool :=
  tree.any (fun node => node.tag == tag)

/-- Pointwise projection of `item_apply_access` at one byte. -/
@[expose] def Node.applyAccess (node : Node) (calls : List CallId) (via : Tag)
    (kind : Access) : Option Node :=
  (applyAccessPerm kind (accessRelation node.tag via)
    (protectorActive calls node.protector) node.perm).map fun perm => { node with perm }

@[expose] def Tree.applyAccess (tree : Tree) (calls : List CallId) (via : Tag)
    (kind : Access) : Option Tree :=
  if tree.containsTag via then tree.mapM (fun node => node.applyAccess calls via kind) else none

/-- Single-byte projection of `memory_access_nonchildren_only`. Its callers supply an
existing source tag. The archive includes local nodes in this pass, including the source. -/
@[expose] def Tree.accessNonChildren (tree : Tree) (calls : List CallId) (via : Tag)
    (kind : Access) : Option Tree :=
  tree.mapM fun node =>
    if (accessRelation node.tag via).isFromAncestor then some node
    else node.applyAccess calls via kind

inductive PointerKind where
  | shared
  | mutable
  | box
  deriving DecidableEq, Repr

inductive RetagKind where
  | default
  | fnEntry
  deriving DecidableEq, Repr

/-- `retag_perm` (`bor_semantics.v`). `none` here means a no-op retag. -/
@[expose] def retagPermission (pointer : PointerKind) (interiorMutable : Bool)
    (kind : RetagKind) : Option Permission :=
  match pointer, interiorMutable, kind with
  | .shared, true, _ => none
  | .shared, false, _ => some .frozen
  | .mutable, true, .default | .box, true, .default => some .reservedIM
  | .mutable, _, _ | .box, _, _ => some (.reserved false)

@[expose] def retagProtector (pointer : PointerKind) (kind : RetagKind)
    (call : CallId) : Option Protector :=
  match kind with
  | .default => none
  | .fnEntry => some ⟨call, if pointer = .box then .weak else .strong⟩

/-- One-byte projection of `RetagIS` and `RetagNoopIS`. `inRange` says whether the byte
is covered by the retag's implicit read. The caller supplies the child index. -/
@[expose] def Tree.retag (tree : Tree) (calls : List CallId) (parent : Tag) (childIndex : Nat)
    (pointer : PointerKind) (interiorMutable : Bool) (kind : RetagKind) (call : CallId)
    (inRange : Bool) : Option (Tree × Tag) := do
  if !(calls.contains call && tree.containsTag parent) then none else
    match retagPermission pointer interiorMutable kind with
    | none => some (tree, parent)
    | some permission => do
        let fresh := parent ++ [childIndex]
        if tree.containsTag fresh then none else
          let extended : Tree := ⟨fresh, retagProtector pointer kind call, ⟨.lazy, permission⟩⟩ :: tree
          let next ← if inRange then extended.applyAccess calls fresh .read else some extended
          return (next, fresh)

/-- The single-byte projection of the archive's protector-end snapshot. Initialized
Active nodes supply writes. Other initialized nodes supply reads. -/
@[expose] def Tree.protectorEndAccesses (tree : Tree) (call : CallId) : List (Tag × Access) :=
  tree.filterMap fun node =>
    if node.protector.map Protector.call == some call && node.perm.init == .initialized then
      some (node.tag, if node.perm.permission == .active then .write else .read)
    else none

/-- Project `EndCallIS` to one byte, visiting the snapshot in node-list order and
removing the call only after applying all implicit accesses. -/
@[expose] def Tree.endCall (tree : Tree) (calls : List CallId) (call : CallId) :
    Option (Tree × List CallId) := do
  if !(calls.contains call) then none else
    let next ← (tree.protectorEndAccesses call).foldlM
      (fun current (tag, kind) => current.accessNonChildren calls tag kind) tree
    return (next, calls.filter (· != call))

/-- One-byte `memory_deallocate` check. The implicit write obeys ordinary protection
rules. Any active strong protector then vetoes deallocation, even at a lazy permission.
The caller handles removal of the allocation after success. -/
@[expose] def Tree.checkDeallocate (tree : Tree) (calls : List CallId) (via : Tag) : Option Unit := do
  let next ← tree.applyAccess calls via .write
  if next.any (fun node => strongProtectorActive calls node.protector) then none else some ()

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25
