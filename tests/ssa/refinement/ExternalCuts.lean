module

import Silmaril.SSA.Refinement.ExternalCuts.Thms

/-! External waits and joint deadlock in Neel Krishnaswami's revised SC equation. -/

namespace SSA.ExternalCuts.Client

open HalfLock Designated.Ref Designated.SC Designated.SC.Std Nom Pool
open scoped ProdAlg

-- Same typing interface, genuine run equality, opposite external-cut answers.
example : CEqReg (RunOrder.SC.Std.poolEq ℕ) n1Ty mixed quiet n1Pre ∧
    RegionNb (mixed (𝔸 := ℕ)) n1Pre ∧
    RegionCuts .nb (quiet (𝔸 := ℕ)) n1Pre ∧ ¬ RegionCuts .nb (mixed (𝔸 := ℕ)) n1Pre :=
  ⟨mixed_eq_quiet, mixed_run_nb.1, quiet_effect _, mixed_not_effect _⟩

-- The failure occurs even at three distinct names for the root, lock and location.
example (s : Finset ℕ) :
    let γ : (model ℕ).env context := ((PUnit.unit, 11), 7)
    input γ ∈ n1Pre.sat γ ∧
      ¬ Generators (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) s .nb (mixed.den γ) (input γ).1 := by
  intro γ
  refine ⟨input_mem γ, fun h => ?_⟩
  obtain ⟨D, D', σ, u, r, _, hs, hk, ho, run, _, _, hu, he, _⟩ := mixed_waits γ s 3
  exact h _ D _ 3 _ none hs hk (fun _ => rfl) ho D' σ _ run u _ _ r hu he

-- Removing the companion exposes the wait, for any continuation and any
-- proposed upper tree avoiding joint deadlock.
example (γ : (model ℕ).env context) (s : Finset ℕ) (c d : (thr ℕ).Tr PUnit)
    (hn : NeverStuck (model ℕ).Mt (thr ℕ).sem (fun _ => ∅) s d (input γ).1) :
    ¬ LeRet (model ℕ).Mt (thr ℕ).sem s (acquireN (lockName γ) c) d (input γ).1 := by
  intro le
  exact jointWait_not_neverStuck (jointWait_half_acquire (thr_precise (invariant γ)) (lockName γ) s c)
    (neverStuck_of_shows le.stuck hn)

-- Transfer a real typing promise to a run-equal region when it exposes its waits.
example {r d : Code ℕ} {ε : Fx} (eq : CEqReg (RunOrder.SC.Std.poolEq ℕ) n1Ty r d n1Pre)
    (hd : Typed d ε) (nb : ε.has .nb) (hx : RegionExposes r n1Pre) :
    RegionNb r n1Pre ∧ RegionCuts .nb r n1Pre := by
  obtain ⟨hv, he⟩ := typed_sound hd
  have hn := (nb_of_effect hv he nb).1
  have h := (RunOrder.SC.Std.ceqReg_poolEq_iff.1 eq).2.2
  exact ⟨(nb_iff eq).2 hn, cuts_of_refines (fun γ q hq D hD hp => (h γ q hq D hD hp).1) hn hx⟩

-- The released effect is stronger than the run reading on these typed terms.
example {ε : Fx} (hm : Typed (mixed (𝔸 := ℕ)) ε) : ¬ ε.has .nb := by
  intro hnb
  obtain ⟨hv, he⟩ := typed_sound hm
  exact mixed_not_effect .nb (nb_of_effect hv he hnb).2

end SSA.ExternalCuts.Client
