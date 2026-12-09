module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Defs
public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall (Program overwrite seq)
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
open ProtectedWrite (write writeAt writeItem)
open Iris.Std.PartialMap

theorem write_member {α : Type} {f : α → Option α} {old next : List α}
    (run : old.mapM f = some next) :
    ∀ y ∈ next, ∃ x ∈ old, f x = some y := by
  induction old generalizing next with
  | nil =>
    simp at run
    subst next
    simp
  | cons x xs ih =>
    cases head : f x with
    | none => simp [List.mapM_cons, head] at run
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [List.mapM_cons, head, tail] at run
      | some ys =>
        simp [List.mapM_cons, head, tail] at run
        subst next
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact ⟨x, .head _, head⟩
        · obtain ⟨before, mem, step⟩ := ih tail item member
          exact ⟨before, .tail _ mem, step⟩

theorem item_effect {calls : List CallId} {via : Tag} {offsets : List Int}
    {before after : Sparse.Item} (step : writeItem calls via offsets before = some after) :
    before.info = after.info ∧
    (∀ off ∉ offsets, before.effective off = after.effective off) ∧
    (∀ off ∈ offsets, writeAt calls via before off = some (after.effective off)) := by
  unfold writeItem at step
  split at step
  next all =>
    cases step
    refine ⟨rfl, ?_, ?_⟩
    · intro off outside
      simp [Sparse.Item.effective, outside]
    · intro off inside
      have valid := List.all_eq_true.mp all off inside
      cases h : writeAt calls via before off with
      | none => simp [h] at valid
      | some lp => simp [Sparse.Item.effective, inside, h]
  next => contradiction

theorem write_map {old new : Sparse.Tree} {calls : List CallId} {place : Sparse.Place}
    (positive : place.size ≠ 0) (step : write old calls place = some new) :
    ∃ writer, old.mapM (writeItem calls writer place.offsets) = some new := by
  unfold write at step
  simp only [positive, ↓reduceIte] at step
  cases found : old.find? (fun it => it.info.tag == place.tag) with
  | none => simp [found] at step
  | some item => exact ⟨item.info.path, by simpa [found] using step⟩

/-- A successful write that reaches an initialized Frozen or Disabled item
leaves that item initialized Disabled. -/
theorem write_denies {relation : Relation} {guard : Bool} {before after : LazyPermission}
    (step : applyAccessPerm .write relation guard before = some after)
    (initialized : before.init = .initialized)
    (denied : before.permission = .frozen ∨ before.permission = .disabled) :
    after = ⟨.initialized, .disabled⟩ := by
  obtain ⟨perm, init, _⟩ := (applyAccessPerm_eq_some_iff ..).mp step
  have afterInit := init.mpr (.inl initialized)
  have afterPerm : after.permission = .disabled := by
    rcases denied with frozen | disabled
    · cases relation <;> simp_all [applyAccessPermInner, Relation.isLocal]
    · cases relation <;> simp_all [applyAccessPermInner, Relation.isLocal]
  cases after
  simp_all

/-- On a covered offset a write invalidates each previously controlled public
view. The proof traces the post-write item to its pre-write member, rules out
reviving Disabled, and applies the actual permission table to Frozen. -/
theorem public_invalidated {old new : Sparse.Tree} {s : Sparse.State}
    {off : Int} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    {place : Sparse.Place} (oldAt : s.blocks place.location.1 = some old)
    (controlled : PublicControl s (place.location.1, off) tag value)
    (positive : place.size ≠ 0) (covered : off ∈ place.offsets)
    (step : write old s.calls place = some new) {item : Sparse.Item}
    (member : item ∈ new) (sameTag : item.info.tag = tag) : ¬ Live item off := by
  obtain ⟨via, mapped⟩ := write_map positive step
  obtain ⟨before, mem, update⟩ := write_member mapped item member
  obtain ⟨info, _, effect⟩ := item_effect update
  have applied := effect off covered
  unfold writeAt at applied
  intro live
  have pre : Live before off := by
    intro oldInit disabled
    have now := write_denies applied oldInit (.inr disabled)
    exact live (congrArg LazyPermission.init now) (congrArg LazyPermission.permission now)
  have owned := (controlled old oldAt before mem ((congrArg Sparse.ItemInfo.tag info).trans sameTag) pre).1.1
  have now := write_denies applied (congrArg LazyPermission.init owned)
    (.inl (congrArg LazyPermission.permission owned))
  exact live (congrArg LazyPermission.init now) (congrArg LazyPermission.permission now)

private theorem public_outside {old new : Sparse.Tree} {s : Sparse.State}
    {b : Block} {off : Int} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    {place : Sparse.Place} (oldAt : s.blocks b = some old)
    (controlled : PublicControl s (b, off) tag value)
    (positive : place.size ≠ 0) (outside : off ∉ place.offsets)
    (step : write old s.calls place = some new) {item : Sparse.Item}
    (member : item ∈ new) (sameTag : item.info.tag = tag) (live : Live item off) :
    PublicOwn new item off ∧ s.heap (b, off) = some value := by
  obtain ⟨via, mapped⟩ := write_map positive step
  obtain ⟨before, mem, update⟩ := write_member mapped item member
  obtain ⟨info, unchanged, _⟩ := item_effect update
  have pre : Live before off := by simpa only [Live, unchanged off outside] using live
  obtain ⟨⟨own, others⟩, byte⟩ :=
    controlled old oldAt before mem ((congrArg Sparse.ItemInfo.tag info).trans sameTag) pre
  refine ⟨⟨(unchanged off outside).symm.trans own, ?_⟩, byte⟩
  intro other otherMem
  obtain ⟨previous, previousMem, updated⟩ := write_member mapped other otherMem
  obtain ⟨otherInfo, otherLookup, _⟩ := item_effect updated
  simpa only [info, otherInfo, otherLookup off outside] using others previous previousMem

theorem public_after_store {s s' : Sparse.State} {program : Program}
    {loc watched : Location} {via tag : Sparse.NumericTag} {stored : Int}
    {value : Sparse.Scalar} {tail : Source.Expr} {out : Thread}
    (actual : Activation.Step program s (seq (.write (.place ⟨loc, via, 1⟩) (.val [.integer stored])) tail) out s')
    (controlled : PublicControl s watched tag value) :
    PublicControl s' watched tag value := by
  obtain ⟨_, _, old, new, atBlock, writeStep, rfl⟩ := Activation.literal_store_step_iff.mp actual
  intro tree treeAt item member sameTag live
  rcases watched with ⟨block, off⟩
  by_cases atWrittenBlock : block = loc.1
  · subst block
    have same := Option.some.inj (by simpa [replaceBlock] using treeAt)
    subst tree
    by_cases atWrittenOffset : off = loc.2
    · subst off
      have covered : loc.2 ∈ (⟨loc, via, 1⟩ : Sparse.Place).offsets := by simp [Sparse.Place.offsets]
      exact (public_invalidated atBlock controlled (Nat.one_ne_zero) covered writeStep member sameTag live).elim
    · have outside : off ∉ (⟨loc, via, 1⟩ : Sparse.Place).offsets := by
        simpa [Sparse.Place.offsets] using atWrittenOffset
      obtain ⟨own, byte⟩ := public_outside atBlock controlled (Nat.one_ne_zero) outside writeStep member sameTag live
      have different : (loc.1, off) ≠ loc := fun eq => atWrittenOffset (congrArg Prod.snd eq)
      exact ⟨own, by simpa [overwrite, different] using byte⟩
  · have oldAt : s.blocks block = some tree := by simpa [replaceBlock, atWrittenBlock] using treeAt
    obtain ⟨own, byte⟩ := controlled tree oldAt item member sameTag live
    have different : (block, off) ≠ loc := fun eq => atWrittenBlock (congrArg Prod.fst eq)
    exact ⟨own, by simpa [overwrite, different] using byte⟩

theorem control_of_local_byte {view : HeapletView} {assigned : Assignment} {i : Nat}
    {s : Sparse.State} {b : Block} {tag : Sparse.NumericTag} {value : Sparse.Scalar}
    (owned : LocalByte view assigned i b tag value s) : LocalControl s (b, 0) tag value := by
  refine ⟨owned.byte, _, _, owned.root, .head _, rfl, ?_, rfl, ?_⟩
  · rfl
  · simp [Entry.Allocation.root]

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
