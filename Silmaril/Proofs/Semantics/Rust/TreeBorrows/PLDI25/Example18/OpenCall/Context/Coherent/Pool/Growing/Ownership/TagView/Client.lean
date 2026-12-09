module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Client

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open Iris Iris.Algebra Iris.Std Iris.Std.PartialMap Iris.BI ProofMode

attribute [local instance] lexOrd

def addr : Location := (1, 0)
private def frozenChild (tag : Sparse.NumericTag) : Sparse.Item :=
  ⟨⟨tag, [0], none, .frozen⟩, fun off =>
    if off = 0 then some ⟨.initialized, .frozen⟩ else none⟩

private def tree : Sparse.Tree := [Entry.Allocation.root 0, frozenChild 1, frozenChild 2]

def before : Sparse.State :=
  { Entry.Allocation.withCell Sparse.empty 1 (.integer 11) with
    blocks := replaceBlock Sparse.empty.blocks 1 tree
    nextTag := 3 }

private def writer : Sparse.Place := ⟨addr, 0, 1⟩
private def afterTree : Sparse.Tree := (ProtectedWrite.write tree before.calls writer).getD []
def after : Sparse.State :=
  { overwrite before addr (.integer 23) with blocks := replaceBlock before.blocks 1 afterTree }

private def table : Program := fun _ => none
private def tail : Source.Expr := .val [.integer 5]
private def redex : Source.Expr := seq (.write (.place writer) (.val [.integer 23])) tail

private theorem actual : Activation.Step table before redex (.inl (seq (.val [.poison]) tail)) after := by
  exact Activation.literal_store_step_iff.mpr ⟨rfl, rfl, tree, afterTree, rfl, rfl, rfl⟩

def tags : Table :=
  Iris.Std.insert (Iris.Std.insert (∅ : Table) 1 .publicTag) 2 .publicTag

def bytes : HeapView.Contents := HeapView.byte (.integer 11)

def views : HeapView.Map :=
  Iris.Std.insert (Iris.Std.insert (∅ : HeapView.Map) (1, 1) bytes) (2, 1) bytes

private theorem keyAt {tag : Sparse.NumericTag} {block : Block} {contents : HeapView.Contents}
    (found : get? views (tag, block) = some contents) :
    (tag = 1 ∨ tag = 2) ∧ block = 1 ∧ contents = bytes := by
  simp [views, LawfulPartialMap.get?_insert_some_iff, get?_empty] at found
  rcases found with ⟨⟨tagEq, blockEq⟩, eq⟩ | ⟨_, ⟨tagEq, blockEq⟩, eq⟩
  · exact ⟨.inr tagEq.symm, blockEq.symm, eq.symm⟩
  · exact ⟨.inl tagEq.symm, blockEq.symm, eq.symm⟩

private theorem projected : PublicProjects tags views before := by
  constructor
  · intro tag block contents found
    obtain ⟨one | two, _, _⟩ := keyAt found
    · subst tag; rfl
    · subst tag; rfl
  · intro _ _ _ _ _ first second
    exact (keyAt first).2.1.trans (keyAt second).2.1.symm
  · intro tag loc value found
    rcases loc with ⟨block, off⟩
    unfold viewByte at found
    cases eq : get? views (tag, block) with
    | none => simp [eq] at found
    | some contents =>
      have readAt : get? contents off = some value := by simpa [eq] using found
      clear found
      obtain ⟨kind, rfl, rfl⟩ := keyAt eq
      have atZero : off = 0 := by
        by_cases atZero : off = 0
        · exact atZero
        · rw [bytes, HeapView.byte, get?_insert_ne (Ne.symm atZero), get?_empty] at readAt
          contradiction
      subst off
      have val : value = .integer 11 := by simpa [bytes, HeapView.byte, get?_insert_eq rfl] using readAt.symm
      subst value
      intro inspected atTree item member same _
      have eqTree : inspected = tree := (Option.some.inj (atTree.symm.trans (show before.blocks 1 = some tree from rfl)))
      subst inspected
      have heap : before.heap (1, 0) = some (.integer 11) := rfl
      refine ⟨?_, heap⟩
      simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at member
      rcases member with rfl | rfl | rfl
      · change 0 = tag at same
        subst tag
        simp at kind
      all_goals
        refine ⟨rfl, ?_⟩
        intro other otherMem
        simp only [tree, List.mem_cons, List.not_mem_nil, _root_.or_false] at otherMem
        rcases otherMem with rfl | rfl | rfl <;>
          first
          | exact True.intro
          | exact (show Permission.active ≠ .disabled from fun eq => Permission.noConfusion eq)
          | exact (show Permission.frozen ≠ .active from fun eq => Permission.noConfusion eq)

variable {GF : BundledGFunctors} [TagView.Resource GF] [HeapView.Resource GF]

local bi (IProp GF)

/-- Two frozen aliases on the same physical byte retain their view fragments
after a real root store disables both. The target view keeps its live control. -/
theorem two_public_aliases (γtag γt γs : GName) :
    ⊢ Authority (GF := GF) γtag tags ∗ ghost_map_auth γt (.own 1) views ∗ ghost_map_auth γs (.own 1) views ∗
      Fragment γtag 1 .publicTag ∗ Fragment γtag 2 .publicTag ∗
      ghost_map_elem γs .discard (1, 1) bytes ∗ ghost_map_elem γs .discard (2, 1) bytes -∗
      ⌜after.heap addr = some (.integer 23) ∧
        (after.blocks 1).map (fun items => items.map (·.effective 0)) =
          some [⟨.initialized, .active⟩, ⟨.initialized, .disabled⟩, ⟨.initialized, .disabled⟩] ∧
        viewByte views 1 addr = some (.integer 11) ∧ viewByte views 2 addr = some (.integer 11) ∧
        PublicControl after addr 1 (.integer 11) ∧ PublicControl after addr 2 (.integer 11)⌝ ∗
      PublicViews γtag γt γs tags views views before after ∗
      Fragment γtag 1 .publicTag ∗ Fragment γtag 2 .publicTag ∗
      ghost_map_elem γs .discard (1, 1) bytes ∗ ghost_map_elem γs .discard (2, 1) bytes := by
  iintro ⟨tags, target, source, tagOne, tagTwo, one, two⟩
  have valid : PublicInterpretation tags views views before before := by
    refine ⟨?_, projected, projected, fun _ _ => rfl⟩
    intro tag kind found
    have bound : tag < before.nextTag := by
      simp [tags, LawfulPartialMap.get?_insert_some_iff, get?_empty] at found
      rcases found with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
    exact ⟨bound, bound⟩
  ihave model : PublicViews γtag γt γs tags views views before before $$ [tags target source]
  · iunfold PublicViews
    iframe tags target source %valid
  ihave ⟨model, tagOne, tagTwo, one, two⟩ := public_store actual
    iprop(Fragment γtag 1 .publicTag ∗ Fragment γtag 2 .publicTag ∗
      ghost_map_elem γs .discard (1, 1) bytes ∗ ghost_map_elem γs .discard (2, 1) bytes)
    $$ [$model $tagOne $tagTwo $one $two]
  have zero : get? bytes 0 = some (.integer 11) := rfl
  ihave ⟨%controlOne, model, tagOne, one⟩ := public_lookup zero $$ [$model $tagOne $one]
  ihave ⟨%controlTwo, model, tagTwo, two⟩ := public_lookup zero $$ [$model $tagTwo $two]
  iframe model tagOne tagTwo one two
  ipureintro
  exact ⟨rfl, rfl, controlOne.2.1, controlTwo.2.1, controlOne.2.2.1, controlTwo.2.2.1⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Client
