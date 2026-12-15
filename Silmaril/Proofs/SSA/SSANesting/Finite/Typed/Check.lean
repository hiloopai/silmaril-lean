module

public import Silmaril.SSA.SSANesting.Finite.Typed.Defs

/-! Correctness of the nesting test and parent search on typed interfaces. -/

public section

namespace SSA.Ord.Iface.Proofs

open scoped NestingCheck

variable {S : Sig} {Γ L : Ctx S} {P : Iface S Γ L}

private theorem covers (N : Ctx S) (b : Lab N) : b ∈ NestingCheck.labels N := by
  induction N with
  | nil => exact nomatch b.2
  | cons A N ih =>
    rcases b with ⟨B, x⟩
    cases x with
    | z => exact List.mem_cons_self
    | s y => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨B, y⟩, ih _, rfl⟩)

/-- No finiteness or type-equality assumptions on the signature. -/
theorem checkNesting_iff : P.checkNesting = true ↔ P.flow.UseFresh ∧ P.flow.Nesting := by
  exact Flow.checkNesting_iff

/-- Decide whether the entire reachable table has a typed dominance derivation. -/
theorem checkNesting_iff_derives (hr : ∀ b, P.flow.Reach (some b)) :
    P.checkNesting = true ↔ ∃ D, P.Derives (fun _ => True) D := by
  rw [checkNesting_iff, derives_all_iff_live hr, Flow.nesting_iff hr]
  exact and_congr_right fun _ => and_iff_left P.flow_consistent

/-- The parent search succeeds for every reachable label on an accepted interface. -/
theorem findNestParent_eq (b : Lab P.N) (hr : P.flow.Reach (some b))
    (h : P.checkNesting = true) : P.findNestParent b = some (P.flow.nestingTree b) := by
  exact Flow.findNestParent_eq _ (covers P.N) b hr (checkNesting_iff.mp h).2.entry

/-- The computed parents, with the reachability proofs erased, are precisely
those of a typed derivation for the surviving table. -/
theorem checked_reachable_tree (h : P.checkNesting = true) :
    P.Derives (fun b => P.flow.Reach (some b)) P.flow.reachableFlow.nestingTree ∧
      ∀ b : {b // P.flow.Reach (some b)},
        P.findNestParent b.val = some ((P.flow.reachableFlow.nestingTree b).map Subtype.val) := by
  obtain ⟨hf, hn⟩ := checkNesting_iff.mp h
  refine ⟨(derives_reachable_nestingTree hf hn.entry).2, ?_⟩
  intro b
  have hr : ∀ i, P.flow.Reach (some i) ↔ ∃ j : {i // P.flow.Reach (some i)}, j.val = i :=
    fun i => ⟨fun hi => ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.property⟩
  exact (findNestParent_eq _ b.property h).trans
    (congrArg some (Flow.nestingTree_comap hr hn.entry b).symm)

end SSA.Ord.Iface.Proofs
