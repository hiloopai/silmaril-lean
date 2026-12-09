module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sequential.Defs

/-!
# Sparse addressed scalar copies (PLDI 2025)

Source: the Tree Borrows directory of the [Zenodo artifact](https://zenodo.org/records/15002703)
pinned in `PLDI25.Defs`. `lang_base.v:item, item_lookup` keeps a default permission
and a finite map of explicit entries. `bor_semantics.v:mem_apply_range'_spec,
permissions_apply_range', item_apply_access, tree_apply_access` updates those maps.
The sparse update traverses items first and materializes a permission entry at every
covered offset, even when its value equals the lazy default.

The flat tree records each item's numeric tag and its strict ancestors from root
to parent. This represents the archive's ordered tree on valid inputs. A path
includes its own numeric tag, including the singleton encoding for absent tags.
A pointer can therefore be copied even when its tag is missing from the pointed-to
block. Block numbers represent the archive's positive identifiers in `Nat`.

This fragment implements the scalar copy and the literal copy/bind prefix. The
continuation is an expression in the addressed encoding. No primitive-step
relation for arbitrary archive contexts or translation of arbitrary continuations
is defined here. `State.Valid` retains finite support, tag/ancestry and freshness
conditions, block/heap domain agreement, and `item_wf`'s local permission
conditions. The remaining `state_wf` clauses include the root's per-offset
heap agreement and the initialization, activity, protector and cousin
constraints between nodes.
-/

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse

abbrev NumericTag := Nat

structure Place where
  location : Location
  tag : NumericTag
  size : Nat

inductive Scalar where
  | poison
  | integer (value : Int)
  | pointer (location : Location) (tag : NumericTag)
  | function (name : String)
  | callId (call : CallId)
  deriving DecidableEq, Repr

abbrev Value := List Scalar
abbrev Heap := Location → Option Scalar
abbrev Entries := Int → Option LazyPermission

structure ItemInfo where
  tag : NumericTag
  ancestors : List NumericTag
  protector : Option Protector
  defaultPerm : Permission

@[expose] def ItemInfo.path (info : ItemInfo) : Tag := info.ancestors ++ [info.tag]

structure Item where
  info : ItemInfo
  entries : Entries

abbrev Tree := List Item
abbrev Blocks := Block → Option Tree
abbrev Layout := Block → Option (List ItemInfo)

@[expose] def Blocks.layout (blocks : Blocks) : Layout :=
  fun b => (blocks b).map (List.map Item.info)

/-- Use the within-block numeric tag lookup. A missing tag still has an encoding
for place syntax and heap pointers. Its last component cannot name a different tag. -/
@[expose] def tagPath (items : List ItemInfo) (tag : NumericTag) : Tag :=
  ((items.find? fun info => info.tag == tag).map ItemInfo.path).getD [tag]

@[expose] def Layout.path (layout : Layout) (block : Block) (tag : NumericTag) : Tag :=
  tagPath ((layout block).getD []) tag

@[expose] def Place.project (p : Place) (layout : Layout) : PLDI25.Place :=
  ⟨p.location, layout.path p.location.1 p.tag, p.size⟩

@[expose] def Place.offsets (p : Place) : List Int :=
  (List.range p.size).map fun (i : Nat) => p.location.2 + (i : Int)

@[expose] def Place.locations (p : Place) : List Location :=
  p.offsets.map fun off => (p.location.1, off)

@[expose] def Scalar.project (layout : Layout) : Scalar → PLDI25.Scalar
  | .poison => .poison
  | .integer n => .integer n
  | .pointer loc tag => .pointer loc (layout.path loc.1 tag)
  | .function fn => .function fn
  | .callId call => .callId call

@[expose] def Item.effective (item : Item) (off : Int) : LazyPermission :=
  (item.entries off).getD ⟨.lazy, item.info.defaultPerm⟩

@[expose] def Item.project (off : Int) (item : Item) : Node :=
  ⟨item.info.path, item.info.protector, item.effective off⟩

@[expose] def Blocks.project (blocks : Blocks) : Forest :=
  fun (b, off) => (blocks b).map (List.map (Item.project off))

@[expose] def Item.readAt (item : Item) (calls : List CallId) (via : Tag)
    (off : Int) : Option LazyPermission :=
  applyAccessPerm .read (accessRelation item.info.path via)
    (protectorActive calls item.info.protector) (item.effective off)

/-- Pointwise specification of the finite-map insertions in
`bor_semantics.v:mem_apply_range'_spec`. Each key in the range is visited once
in the archive, so the old lookup at that key is the input to its update. -/
@[expose] def Item.read (item : Item) (calls : List CallId) (via : Tag)
    (offsets : List Int) : Option Item :=
  if offsets.all (fun off => (item.readAt calls via off).isSome) then
    some { item with entries := fun off =>
      if off ∈ offsets then item.readAt calls via off else item.entries off }
  else none

/-- Positive-size borrow check (`trees_contain` and `apply_within_trees`).
The tag presence test is on the numeric tag, independently of projection. -/
@[expose] def Blocks.read (blocks : Blocks) (calls : List CallId) (p : Place) : Option Blocks := do
  let items ← blocks p.location.1
  let infos := items.map Item.info
  if infos.any (fun info => info.tag == p.tag) then
    let next ← items.mapM fun item => item.read calls (tagPath infos p.tag) p.offsets
    pure fun b => if b = p.location.1 then some next else blocks b
  else none

structure State where
  heap : Heap
  blocks : Blocks
  calls : List CallId
  nextTag : Nat
  nextCall : CallId

/-- The frozen Tree Borrows initial state. The memory and trees are empty,
and the distinguished runtime call zero is live. -/
@[expose] def empty : State :=
  ⟨fun _ => none, fun _ => none, [0], 0, 1⟩

@[expose] def State.project (s : State) : AddressedState :=
  ⟨fun loc => (s.heap loc).map (Scalar.project s.blocks.layout),
    s.blocks.project, s.calls, s.nextTag, s.nextCall⟩

/-- Combined `expr_semantics.v:read_mem, CopyBS` and
`bor_semantics.v:CopyIS, ZeroCopyIS`. Stored poison is a scalar. A failing
nonempty copy has no successor. -/
@[expose] def State.copy (s : State) (p : Place) : Option (Value × State) :=
  if p.size = 0 then some ([], s) else do
    let value ← p.locations.mapM s.heap
    let blocks ← s.blocks.read s.calls p
    pure (value, { s with blocks })

/-- Endpoint of the fixed copy, bind, copy, bind prefix in
`read_read_reorder/read_reorder.v`. Both places are already literal. The
continuation is supplied in the addressed expression encoding. Only the two
closed substitution results are projected into that encoding. -/
@[expose] def PrefixEndpoint (x y : String) (a b : Place)
    (body : Expr) (s : State) (last : Expr) (final : State) : Prop :=
  ∃ va next vb,
    s.copy a = some (va, next) ∧ next.copy b = some (vb, final) ∧
      (body.subst x (.val (va.map (Scalar.project s.blocks.layout)))).subst
        y (.val (vb.map (Scalar.project next.blocks.layout))) = last

/-- Lookup graphs of finite maps. An explicit entry equal to the default still
belongs to the support. -/
@[expose] def FiniteSupport {κ α : Type} (lookup : κ → Option α) : Prop :=
  ∃ keys : List κ, ∀ k, lookup k ≠ none → k ∈ keys

/-- The permission reachability table in `bor_semantics.v:reach`. -/
@[expose] def permissionReaches : Permission → Permission → Prop
  | .reserved false, .reserved _ | .reserved true, .reserved true
  | .reservedIM, .reservedIM => True
  | .reserved _, .active | .reserved _, .frozen | .reserved _, .disabled
  | .reservedIM, .active | .reservedIM, .frozen | .reservedIM, .disabled
  | .active, .active | .active, .frozen | .active, .disabled
  | .frozen, .frozen | .frozen, .disabled | .disabled, .disabled => True
  | _, _ => False

/-- The mutable-entry obligations of `defs.v:item_wf`, plus finiteness. The
default is exempted from the reachability check when it is Disabled, as in Coq. -/
structure Item.Valid (item : Item) : Prop where
  finite : FiniteSupport item.entries
  defaultValid : item.info.defaultPerm ≠ .active
  reservedIM : ∀ off, item.info.protector.isSome = true →
    (item.effective off).permission ≠ .reservedIM
  initialized : ∀ off perm, item.entries off = some perm → perm.WellFormed
  reachable : ∀ off perm, item.entries off = some perm → item.info.defaultPerm ≠ .disabled →
    permissionReaches item.info.defaultPerm perm.permission

/-- Structural and freshness hypotheses for the retained source metadata. Each
live allocation has one root, and every listed ancestry is realized in its tree. -/
structure MetadataValid (layout : Layout) (heap : Heap) (calls : List CallId)
    (nextTag : Nat) (nextCall : CallId) : Prop where
  blocksFinite : FiniteSupport layout
  heapFinite : FiniteSupport heap
  callsUnique : calls.Nodup
  callsFresh : ∀ call ∈ calls, call < nextCall
  treeValid : ∀ b infos, layout b = some infos →
    0 < b ∧ (infos.map ItemInfo.tag).Nodup ∧
    (∃ root ∈ infos, root.ancestors = [] ∧ root.protector = none ∧ root.defaultPerm = .disabled ∧
      ∀ item ∈ infos, item = root ∨ root.tag ∈ item.ancestors) ∧
    ∀ item ∈ infos, item.tag < nextTag ∧
      (∀ prot, item.protector = some prot → prot.call < nextCall) ∧
      (∀ parents parent rest, item.ancestors = parents ++ parent :: rest →
        ∃ ancestor ∈ infos, ancestor.tag = parent ∧ ancestor.ancestors = parents)
  tagsUnique : ∀ b c xs ys i j, layout b = some xs → layout c = some ys →
    i ∈ xs → j ∈ ys → i.tag = j.tag → b = c
  sameBlocks : ∀ b, (layout b).isSome = true ↔ ∃ off, heap (b, off) ≠ none

/-- The source validity conditions used by this fragment. The archive's additional
root/heap and inter-node permission invariants in `defs.v:state_wf` are separate. -/
structure State.Valid (s : State) : Prop where
  metadata : MetadataValid s.blocks.layout s.heap s.calls s.nextTag s.nextCall
  items : ∀ b tree, s.blocks b = some tree → ∀ item ∈ tree, item.Valid

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Sparse
