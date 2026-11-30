module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse.Defs

/-!
# The Tree Borrows invariant for an asymmetric protected write

Source paths are relative to `coq_artifact/simuliris/theories/tree_borrows/` in
[Zenodo 15002703](https://zenodo.org/records/15002703/files/coq_artifact.zip),
SHA-256 `13f8d9320f228e29eb41cfb72166bf5a8ba542f2b92da330d76d324e794a7b9b`.

The constructors follow `trees_equal/trees_equal_base.v:perm_eq_up_to_C` and
`trees_equal/disabled_in_practice.v` on effective one-byte permissions. Paths
encode tags and all their relationships. The sparse relation quantifies over
every signed offset, including offsets supplied by lazy defaults.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite

inductive Direction where
  | forwards
  | backwards

@[expose] def Direction.flip : Direction → Direction
  | .forwards => .backwards
  | .backwards => .forwards

inductive PseudoConflicted (calls : List CallId) (tree : Tree) (tag : Tag) : Bool → Prop where
  | conflicted : PseudoConflicted calls tree tag true
  | cousin (witness : Node) :
      witness ∈ tree → accessRelation witness.tag tag = .cousin →
      protectorActive calls witness.protector = true →
      witness.perm.permission ≠ .disabled → witness.perm.init = .initialized →
      PseudoConflicted calls tree tag false

/-- The protector of the observed tag is a phantom index in the Rocq
`pseudo_disabled`. The active protector in the cousin case belongs to the witness. -/
inductive PseudoDisabled (calls : List CallId) (tree : Tree) (tag : Tag) : Permission → Prop where
  | disabled : PseudoDisabled calls tree tag .disabled
  | cousin (witness : Node) (permission : Permission) :
      witness ∈ tree → accessRelation witness.tag tag = .cousin →
      protectorActive calls witness.protector = true →
      witness.perm = ⟨.initialized, .active⟩ → permission ≠ .reservedIM →
      PseudoDisabled calls tree tag permission

inductive IsDisabled (calls : List CallId) (tree : Tree) (tag : Tag) : LazyPermission → Prop where
  | initialized : IsDisabled calls tree tag ⟨.initialized, .disabled⟩
  | lazy {p : Permission} : PseudoDisabled calls tree tag p → IsDisabled calls tree tag ⟨.lazy, p⟩

/-- The parent relation is inclusive, so the observed tag can itself be the witness. -/
@[expose] def DisabledInPractice (calls : List CallId) (tree : Tree) (tag witness : Tag) : Prop :=
  ∃ node ∈ tree, node.tag = witness ∧ witness <+: tag ∧ IsDisabled calls tree witness node.perm

@[expose] def FrozenInPractice (tree : Tree) (tag witness : Tag) : Prop :=
  ∃ node ∈ tree, node.tag = witness ∧ witness <+: tag ∧ node.perm = ⟨.initialized, .frozen⟩

inductive OneSidedSim (isProtected : Bool) : Permission → Permission → Prop where
  | active : isProtected = false → OneSidedSim isProtected .frozen .active
  | conflicted : isProtected = true → OneSidedSim isProtected (.reserved true) (.reserved false)

@[expose] def DirectionalSim (direction : Direction) (isProtected : Bool) (p q : Permission) : Prop :=
  match direction with
  | .forwards => OneSidedSim isProtected p q
  | .backwards => OneSidedSim isProtected q p

inductive PermEqUpTo (calls : List CallId) (left right : Tree) (tag : Tag)
    (protector : Option Protector) (direction : Direction) : LazyPermission → LazyPermission → Prop where
  | refl (p : LazyPermission) : PermEqUpTo calls left right tag protector direction p p
  | pseudo (init : InitStatus) {p q : Bool} :
      protectorActive calls protector = true →
      PseudoConflicted calls left tag p → PseudoConflicted calls right tag q →
      PermEqUpTo calls left right tag protector direction ⟨init, .reserved p⟩ ⟨init, .reserved q⟩
  | postProtector (init : InitStatus) (p q : Bool) :
      protectorActive calls protector = false →
      PermEqUpTo calls left right tag protector direction ⟨init, .reserved p⟩ ⟨init, .reserved q⟩
  | pseudoDisabled {p q : Permission} :
      PseudoDisabled calls left tag p → PseudoDisabled calls right tag q →
      PermEqUpTo calls left right tag protector direction ⟨.lazy, p⟩ ⟨.lazy, q⟩
  | disabledParent (witness : Tag) {p q : LazyPermission} :
      DisabledInPractice calls left tag witness → DisabledInPractice calls right tag witness →
      p.init = q.init → PermEqUpTo calls left right tag protector direction p q
  | frozenParent (witness : Tag) (init : InitStatus) (p q : Bool) :
      FrozenInPractice (match direction with | .forwards => left | .backwards => right) tag witness →
      PermEqUpTo calls left right tag protector direction ⟨init, .reserved p⟩ ⟨init, .reserved q⟩
  | directional (init : InitStatus) {p q : Permission} :
      DirectionalSim direction (protectorActive calls protector) p q →
      PermEqUpTo calls left right tag protector direction ⟨init, p⟩ ⟨init, q⟩

/-- Ordered path encoding of `tree_equal` at one offset. Shared paths and
protectors fix tag membership and relatedness. The write proof uses unique tags. -/
structure TreeEqual (calls : List CallId) (direction : Direction) (left right : Tree) : Prop where
  metadata : left.map (fun node => (node.tag, node.protector)) =
    right.map (fun node => (node.tag, node.protector))
  permissions : ∀ a ∈ left, ∀ b ∈ right, a.tag = b.tag →
    a.protector = b.protector ∧ PermEqUpTo calls left right a.tag a.protector direction a.perm b.perm

/-- The pointwise premises of `tree_equal_asymmetric_write_pre_protected`. This
match uses the operational orientation of `accessRelation`, the inverse of
the relatedness used in its Rocq premise. -/
@[expose] def WriteShape (calls : List CallId) (tree : Tree) (via : Tag) : Prop :=
  ∀ node ∈ tree,
    match accessRelation node.tag via with
    | .self | .descendant _ => node.perm = ⟨.initialized, .active⟩
    | .ancestor true => node.perm.permission = .disabled
    | .ancestor false => True
    | .cousin =>
      match node.perm.permission with
      | .disabled => True
      | .reservedIM => protectorActive calls node.protector = false
      | _ => node.perm.init = .lazy

/-- The part of the tree structure used by the proof. A strict descendant
lies below an immediate child of the writing tag. -/
@[expose] def HasImmediateChildren (paths : List Tag) (via : Tag) : Prop :=
  ∀ tag ∈ paths, (accessRelation tag via).isFromAncestor = true →
    ∃ child ∈ paths, accessRelation child via = .ancestor true ∧ child <+: tag

/-- The sparse form of the permission relation for a single allocation. -/
@[expose] def SparseTreeEqual (calls : List CallId) (direction : Direction)
    (left right : Sparse.Tree) : Prop :=
  ∀ off, TreeEqual calls direction (left.map (Sparse.Item.project off))
    (right.map (Sparse.Item.project off))

/-- The call set is held fixed. The covered access uses the old effective lookup
and materializes the result even when it equals the lazy default.
`bor_semantics.v:item_apply_access, memory_access, WriteIS`. -/
@[expose] def writeAt (calls : List CallId) (via : Tag) (item : Sparse.Item)
    (off : Int) : Option LazyPermission :=
  applyAccessPerm .write (accessRelation item.info.path via)
    (protectorActive calls item.info.protector) (item.effective off)

@[expose] def writeItem (calls : List CallId) (via : Tag) (offsets : List Int)
    (item : Sparse.Item) : Option Sparse.Item :=
  if offsets.all (fun off => (writeAt calls via item off).isSome) then
    some { item with entries := fun off =>
      if off ∈ offsets then writeAt calls via item off else item.entries off }
  else none

/-- The borrow-tree part of `WriteIS` and `ZeroWriteIS`, on the allocation
selected by the place. A nonempty write checks the numeric tag in that tree. -/
@[expose] def write (tree : Sparse.Tree) (calls : List CallId) (place : Sparse.Place) :
    Option Sparse.Tree :=
  if place.size = 0 then some tree else do
    let accessed ← tree.find? (fun item => item.info.tag == place.tag)
    tree.mapM (writeItem calls accessed.info.path place.offsets)

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.ProtectedWrite
