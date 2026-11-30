module

public import Silmaril.Logic.Smt.DPLLT.Calculus.Search.Defs
import Silmaril.Proofs.Logic.Smt.DPLLT.Calculus.Search.Local

public section

namespace Silmaril.Logic.Smt.DPLLT.Calculus.Search.Proofs

variable {U : Type} {A : Uflia.Signature U} {atoms : AtomMap A}
variable {oracle : TheoryOracle atoms} {F : Problem atoms} {σ : Trail atoms}

theorem liveLeaf_total {leaf : Trail atoms} (live : LiveLeaf F σ leaf) : Total leaf := by
  induction live with
  | @here start h =>
    cases hs : step F start <;> simp [hs, Step.isLeaf] at h
    assumption
  | descend _ _ ih => exact ih

private theorem allLive_step (P : Trail atoms → Prop) :
    (∀ leaf, LiveLeaf F σ leaf → P leaf) ↔
      ((step F σ).isLeaf = true → P σ) ∧
        ∀ child ∈ (step F σ).children, ∀ leaf, LiveLeaf F child leaf → P leaf := by
  constructor
  · intro all
    exact ⟨fun h => all _ (.here h), fun _ h _ live => all _ (.descend h live)⟩
  · rintro ⟨here, descend⟩ leaf (h | ⟨next, h⟩)
    · exact here h
    · exact descend _ next _ h

theorem coverage (oracle : TheoryOracle atoms) (F : Problem atoms) (σ : Trail atoms) :
    ((∀ leaf, LiveLeaf F σ leaf → (oracle leaf).isSome = true) →
      (searchFrom oracle F σ).isSome = true) ∧
    (IsUnsat (searchFrom oracle F σ) ↔ ∀ leaf, LiveLeaf F σ leaf → oracle.Refutes leaf) := by
  induction σ using (measure fun τ : Trail atoms => (freshAtoms τ).length).wf.induction with
  | h σ ih =>
    have descend (l : Literal atoms) (fresh : Fresh σ l.atom) :=
      ih (l :: σ) (fresh_count_lt _ (List.mem_finRange _) fresh)
    rw [searchFrom.eq_def, allLive_step, allLive_step]
    cases step F σ with
    | conflict => simp [Step.isLeaf, Step.children, IsUnsat]
    | unit C l member unit =>
      have below := descend l unit.1
      cases hr : searchFrom oracle F (l :: σ) <;>
        simp_all [Step.isLeaf, Step.children, IsUnsat]
    | split l fresh =>
      have first := descend l fresh
      have second := descend (opposite l) fresh
      cases h₁ : searchFrom oracle F (l :: σ) with
      | none =>
        cases h₂ : searchFrom oracle F (opposite l :: σ) with
        | none => simp_all [Step.isLeaf, Step.children, IsUnsat]
        | some secondAnswer =>
          obtain ⟨result, _⟩ := secondAnswer
          cases result <;> simp_all [Step.isLeaf, Step.children, IsUnsat]
      | some firstAnswer =>
        obtain ⟨result, _⟩ := firstAnswer
        cases result with
        | sat => simp_all [Step.isLeaf, Step.children, IsUnsat]
        | unsat =>
          cases h₂ : searchFrom oracle F (opposite l :: σ) <;>
            simp_all [Step.isLeaf, Step.children, IsUnsat]
    | leaf =>
      simp [Step.isLeaf, Step.children]
      split <;> simp_all [IsUnsat, TheoryOracle.Refutes]

end Silmaril.Logic.Smt.DPLLT.Calculus.Search.Proofs
