module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Defs
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Activation.Aliases.Thms
import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Thms
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView.Control

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.TagView
  (item_effect)
open ProtectedWrite

private theorem write_forward {α : Type} {f : α → Option α} {old next : List α}
    (run : old.mapM f = some next) {item : α} (member : item ∈ old) :
    ∃ after ∈ next, f item = some after := by
  have aligned := List.mapM_eq_some_iff_forall₂.mp run
  clear run
  induction aligned with
  | nil => simp at member
  | cons step _ ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, .head _, step⟩
    · obtain ⟨after, mem, effect⟩ := ih member
      exact ⟨after, .tail _ mem, effect⟩

private theorem cousin_incomparable {a b : Tag} (rel : accessRelation a b = .cousin) :
    ¬ a <+: b ∧ ¬ b <+: a := by
  unfold accessRelation at rel
  split at rel
  · contradiction
  split at rel
  · contradiction
  split at rel
  · contradiction
  rename_i left right
  exact ⟨fun h => left (List.isPrefixOf_iff_prefix.mpr h),
    fun h => right (List.isPrefixOf_iff_prefix.mpr h)⟩

/-- At the written byte, a disabled ancestor remains a witness. A literal
Disabled item rejects a local write. For a pseudo-disabled item a local
write would be foreign to its initialized protected Active cousin, which
would reject the whole write. The actual foreign effect on the ancestor
then leaves its non-interior-mutable permission Disabled. -/
theorem disabled_after_mapped_write_range {calls actualCalls : List CallId} {old next : Sparse.Tree}
    {via tag witness : Tag} {off : Int} {offsets : List Int}
    (guards : ∀ item ∈ old, protectorActive actualCalls item.info.protector =
      protectorActive calls item.info.protector)
    (run : old.mapM (writeItem actualCalls via offsets) = some next)
    (covered : off ∈ offsets)
    (oldDisabled : DisabledInPractice calls (old.map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls (next.map (Sparse.Item.project off)) tag witness := by
  obtain ⟨_, atTree, path, parent, disabled⟩ := oldDisabled
  obtain ⟨item, member, rfl⟩ := List.mem_map.mp atTree
  obtain ⟨nextItem, nextMem, step⟩ := write_forward run member
  obtain ⟨info, _, effect⟩ := item_effect step
  have applied := effect off covered
  change IsDisabled calls (old.map (Sparse.Item.project off)) witness (item.effective off) at disabled
  have classify : (item.effective off).permission ≠ .reservedIM ∧
      (accessRelation item.info.path via).isLocal = false := by
    have literal (perm : (item.effective off).permission = .disabled) :
        (item.effective off).permission ≠ .reservedIM ∧
          (accessRelation item.info.path via).isLocal = false := by
      refine ⟨by simp [perm], Bool.eq_false_iff.mpr ?_⟩
      intro isLocal
      unfold writeAt at applied
      simp [applyAccessPerm, applyAccessPermInner, perm, isLocal] at applied
    cases oldPerm : item.effective off with
    | mk init perm =>
      rw [oldPerm] at disabled
      cases disabled with
      | initialized => simpa only [oldPerm] using literal (congrArg LazyPermission.permission oldPerm)
      | lazy reason =>
        cases reason with
        | disabled => simpa only [oldPerm] using literal (congrArg LazyPermission.permission oldPerm)
        | cousin cousin cousinPerm inTree relation active enabled notInterior =>
          obtain ⟨other, otherMem, rfl⟩ := List.mem_map.mp inTree
          have inc := cousin_incomparable relation
          refine ⟨by simpa only [oldPerm] using notInterior, Bool.eq_false_iff.mpr ?_⟩
          intro isLocal
          have witnessPrefix := (accessRelation_isLocal_iff ..).mp isLocal
          have foreign : (accessRelation other.info.path via).isLocal = false := by
            apply Bool.eq_false_iff.mpr
            intro isLocalOther
            have otherPrefix := (accessRelation_isLocal_iff ..).mp isLocalOther
            rcases List.prefix_or_prefix_of_prefix otherPrefix witnessPrefix with left | right
            · exact inc.1 (path ▸ left)
            · exact inc.2 (path ▸ right)
          obtain ⟨otherNext, _, otherStep⟩ := write_forward run otherMem
          have otherEffect := (item_effect otherStep).2.2 off covered
          change other.effective off = ⟨.initialized, .active⟩ at enabled
          change protectorActive calls other.info.protector = true at active
          unfold writeAt at otherEffect
          rw [Activation.foreign_write foreign, guards other otherMem, active, enabled] at otherEffect
          simp at otherEffect
  have gone : (nextItem.effective off).permission = .disabled := by
    unfold writeAt at applied
    rw [Activation.foreign_write classify.2] at applied
    cases guard : protectorActive actualCalls item.info.protector <;>
      cases init : (item.effective off).init <;>
      simp [guard, init, classify.1] at applied
    all_goals exact (congrArg LazyPermission.permission applied).symm
  refine ⟨nextItem.project off, List.mem_map_of_mem nextMem, ?_, parent, ?_⟩
  · simpa only [Sparse.Item.project, ← info] using path
  · change IsDisabled calls (next.map (Sparse.Item.project off)) witness (nextItem.effective off)
    cases h : nextItem.effective off with
    | mk init perm =>
      have eq : perm = .disabled := (congrArg LazyPermission.permission h).symm.trans gone
      subst perm
      cases init
      · exact .lazy .disabled
      · exact .initialized

theorem disabled_after_mapped_write {calls actualCalls : List CallId} {old next : Sparse.Tree}
    {via tag witness : Tag} {off : Int}
    (guards : ∀ item ∈ old, protectorActive actualCalls item.info.protector =
      protectorActive calls item.info.protector)
    (run : old.mapM (writeItem actualCalls via [off]) = some next)
    (oldDisabled : DisabledInPractice calls (old.map (Sparse.Item.project off)) tag witness) :
    DisabledInPractice calls (next.map (Sparse.Item.project off)) tag witness :=
  disabled_after_mapped_write_range guards run (.head _) oldDisabled

/-- Every related pair agrees about ReservedIM unless the relation already
carries shared disabled-ancestor witnesses. -/
theorem interior_or_disabled {calls : List CallId} {left right : Tree} {tag : Tag}
    {guard : Option Protector} {dir : Direction} {a b : LazyPermission}
    (related : PermEqUpTo calls left right tag guard dir a b) :
    (a.permission = .reservedIM ↔ b.permission = .reservedIM) ∨
      ∃ witness, DisabledInPractice calls left tag witness ∧ DisabledInPractice calls right tag witness := by
  have pseudoNot {tree : Tree} {p : Permission} (pseudo : PseudoDisabled calls tree tag p) :
      p ≠ .reservedIM := by
    cases pseudo with
    | disabled => exact fun impossible => Permission.noConfusion impossible
    | cousin _ _ _ _ _ _ noIM => exact noIM
  cases related with
  | refl => exact .inl Iff.rfl
  | pseudo | postProtector | frozenParent => exact .inl (by simp)
  | pseudoDisabled aOff bOff => exact .inl (by simp [pseudoNot aOff, pseudoNot bOff])
  | disabledParent witness leftOff rightOff _ => exact .inr ⟨witness, leftOff, rightOff⟩
  | directional _ sim =>
    cases dir <;> cases sim <;> exact .inl (by simp)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource
