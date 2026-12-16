module

public import Silmaril.Proofs.SSA.ContextsComparison.Opaque.Out

/-! # Failure of uniform observational representation for typed regions -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {Φ : Fills → threads.Tr Unit} {Q : Finset ℤ → Set (Unit × Piece)} {D : Finset ℤ}

private theorem only_div {c : threads.Tr Unit} (h : closed c = some {none}) : ¬ HasExit c := by
  rintro ⟨O, o, e, m⟩
  rw [Option.some.inj (e.symm.trans h), Set.mem_singleton_iff] at m
  cases m

theorem obstruction (hc : Safe Φ Q (fun _ => ∅) D (piece red)) :
    ∃ a b, (a || b) = true ∧
      closed (Φ (regFill (region a b))) ≠ closed ((loop.plug (region a b)).den ()) := by
  by_contra! h
  have ret := (h true true rfl).trans (out_loop true true)
  have left := (h true false rfl).trans (out_loop true false)
  have right := (h false true rfl).trans (out_loop false true)
  have ex : HasExit (Φ good) := ⟨_, _, ret, Set.mem_singleton _⟩
  exact (exit_imp hc ex).elim (only_div left) (only_div right)

theorem no_typed_representation (Sg : Specs I) (E : CEffAlg threads) (Ax : CAx threads) :
    ¬ ∃ Φ Q D, Pool.Holed I.Mt threads.sem contract Φ Q (fun _ => ∅) D (piece red) ∧
      ∀ r : CTm threads args exits .reg,
        CDer Sg E Ax (.reg .part label r (input args) (E.join E.one E.one)) →
        CValidReg label r (input args) →
        closed (Φ (regFill r)) = closed ((loop.plug r).den ()) := by
  rintro ⟨Φ, Q, D, h, same⟩
  obtain ⟨a, b, _, ne⟩ := obstruction h
  exact ne (same _ (typed_region Sg E Ax a b) (valid a b))

theorem no_representative (D : Finset ℤ) :
    ¬ ∃ Φ, Observed.Represents label (input args) loop done () on D red Φ := by
  rintro ⟨Φ, h, eq⟩
  obtain ⟨a, b, _, ne⟩ := obstruction h
  have e := eq (ContextHoles.Filling.ofTerm (region a b)) (valid a b).has blue both
    (by rw [names]; exact Finset.empty_subset _) joined
  change closed (Φ (regFill (region a b))) = closed (ContextHoles.eval (region a b).den loop ()) at e
  rw [ContextHoles.eval_plug] at e
  exact ne e

end SSA.ContextsComparison.Opaque.Proofs
