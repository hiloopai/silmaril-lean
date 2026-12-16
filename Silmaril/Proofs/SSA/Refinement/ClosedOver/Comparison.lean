module

public import Silmaril.SSA.Refinement.ClosedOver.Safety
public import Silmaril.SSA.Refinement.ClosedOutcomes.Thms

public section

namespace SSA.Refinement.ClosedOver.Proofs

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem W Fml X : Type}
  [NomSepAlg 𝔸 Mem] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {Post : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {t₀ : 𝔸} {g : Part 𝔸 W Fml} {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

variable {c d : Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸} {h : W} {V : RA.View 𝔸} {m : Mem}

-- The post at the second tree can be knowledge-sensitive. Transport
-- only the constant no-stop guarantee needed for the first tree.
theorem equiv (h0 : ∀ a w, M.step a w ≠ some ∅)
    (eq : NoFault.EquivS M sem (fun _ => ∅) s c d (h, emp))
    (hv : ValidRuns M sem Post (fun _ => ∅) s d (h, emp)) (hc : R.CurAt V h m) :
    let a := (St.init (Tree.forget c), Views.init V)
    let b := (St.init (Tree.forget d), Views.init V)
    ¬ RPoolFaults R.MR a m ∧ ¬ RPoolFaults R.MR b m ∧
      (outR R.MR a m).map (fun O => Option.map R.eraseRun '' O) =
        (outR R.MR b m).map (fun O => Option.map R.eraseRun '' O) ∧
      (RPoolDeadlocks9BA R.MR a m ↔ RPoolDeadlocks9BA R.MR b m) := by
  have valid := StopTransfer.fixed_down eq.1 (hv.conseq (fun _ => Set.subset_univ _) (fun _ => subset_rfl))
  obtain ⟨p, ⟨f, hj⟩, eh, _⟩ := id hc
  have join : Join h (R.erase f) (R.erase m) := eh ▸ R.erase_join (join_comm hj)
  have same := (ClosedOutcomes.outcomes_eq R.sc_equivariant R.sc_noInvent R.sc_w1 h0 eq hv join).2
  refine ⟨ClosedOver.not_faults valid hc, ClosedOver.not_faults hv hc, ?_, ?_⟩
  · rw [outR_erase valid hc, outR_erase hv hc, ← DeadlockOutcomes.legacy_outcomes,
      ← DeadlockOutcomes.legacy_outcomes]
    exact congrArg DeadlockOutcomes.legacy same
  · rw [deadlocks_iff valid hc, deadlocks_iff hv hc]
    change .deadlock ∈ ClosedOutcomes.observed M c (R.erase m) ↔
      .deadlock ∈ ClosedOutcomes.observed M d (R.erase m)
    rw [same]

end SSA.Refinement.ClosedOver.Proofs
