module

public import Silmaril.Calculi.SSABridge.Dataflow.Equations

/-! # A pure representative would make two independent choices agree -/

public section

namespace Silmaril.Calculi.SSABridge.Proofs.Dataflow

open SSABridge.Dataflow Model Isotope Elgot.Nondet
open Elgot.ParallelPairing (bindPair)

variable {P E : Type} (a : Plan P E)

private theorem pure_of_dup
    (h : (a.outcomes >>= fun x => bindPair (pure x) (pure x)) = bindPair a.outcomes a.outcomes) :
    a.pure := by
  have both : (a.sample false, a.sample true) ∈ₘ bindPair a.outcomes a.outcomes :=
    (mem_pair _ _ _).mpr ⟨a.sample_mem false, a.sample_mem true⟩
  rw [← h] at both
  simp only [bindPair, pure_bind, mem_bind_iff, mem_pure_iff] at both
  obtain ⟨_, _, eq⟩ := both
  exact a.sample_eq_iff.mp ((congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm)

open LetIter.LocallyNameless in
theorem pure_of_iter {t : Tm Empty (Op (sig P E)) 2}
    (hp : Pure false t) (h : AbortEquiv false .nil β (toIter a.source) t B) : a.pure := by
  let d := derivation a.source
  let dup : Derivation (Op (sig P E)) (.nil : Ctx Empty (Ty Unit)) (β.snoc B)
      (.pair (.bv 0) (.bv 0)) (product B B) := .pair .bv .bv
  have beta : AbortEquiv false .nil β (.let₁ t (.pair (.bv 0) (.bv 0))) (.pair t t) (product B B) :=
    .equiv (.letBeta hp h.hasType.2 (.pair .bv .bv))
  have eq := (Refinement.let₁ h (.refl (HasType.pair (.bv (ι := 0)) (.bv (ι := 0))))).trans
    (beta.trans (.pair h.symm h.symm))
  have obs := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (atom P E)
    (instructions P E false) (respectsPure P E false) eq (.let₁ d dup) (.pair d d) (inputs P E)
  apply pure_of_dup
  rw [← Plan.iterRun_eq false]
  exact obs

theorem pure_of_par {t : LetParIter.Tm Empty (Op (sig P E)) 2}
    (d : Parallel.Derivation (Op (sig P E)) .nil β t B)
    (hp : Parallel.Pure false t) (h : LetParIter.Equiv false .nil a.typing d) : a.pure := by
  let dup : Parallel.Derivation (tier := .iter) (Op (sig P E)) (.nil : Ctx Empty (Ty Unit))
      (β.snoc B) (.pair (.bv 0) (.bv 0)) (product B B) := .pair .bv .bv
  have beta : LetParIter.Equiv false .nil (.let₁ d dup) (.pair d d) := .letBeta d dup hp
  have eq := (LetParIter.Equiv.let₁ h (.refl dup)).trans (beta.trans (.pair h.symm h.symm))
  let _ := types P E
  let _ := nativeInstructions P E false
  have obs := LetParIter.sound (ε := Bool) Elgot.Nondet.parallelPairing eq
    PUnit.unit ((PUnit.unit, Value.input (P := P) (E := E) true), Value.input (P := P) (E := E) false)
  apply pure_of_dup
  rw [← Plan.parRun_eq false]
  exact obs

end Silmaril.Calculi.SSABridge.Proofs.Dataflow
