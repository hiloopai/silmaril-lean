module

import Silmaril.SSA.KrishnaswamiSoundRuns.Thms

/-!
# Public clients of Neel Krishnaswami's SC and RA soundness on runs

New Silmaril examples, 17 December 2026. See `NOTICES/KrishnaswamiSSA`.
The label equation is a derivation for both flags on the standard heap.
-/

namespace SSA.AuthorSoundRunsTest

open Designated Designated.Ref Designated.SC Designated.SC.Std
open scoped ProdAlg

noncomputable section

private def rules (_ : Bool) (r : SSA.Ref.CRuleD16) : Prop :=
  r = .stoup ∨ r = .pair ∨ r = .fst ∨ r = .andBeta1

private abbrev Der := RunOrder.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ) rules

variable {Γ : Ctx SSA.Std.sigD16} {ξ : Comp Γ} {k : SSA.Std.sigD16.LTy}
  (L : LTyR (thr ℕ).parts Γ k)

private abbrev project : CTm (thr ℕ) Γ ξ k (.lab k) := .fst (.pair .stoup .stoup)

private theorem projection (b : Bool) :
    Der (.eqLab (ξ := ξ) b L project .stoup L) := by
  have h : Der (.lab (ξ := ξ) .part L .stoup L) := .stoup (by simp [rules]) .part
  exact .andBeta1 (by simp [rules])
    (.fst (by simp [rules]) .part (.pair (by simp [rules]) .part h h)) h

-- With parametric effects there is no sequencing or loop hypothesis.
example : CEqLabRuns (SSA.SC.Std.poolEqRuns ℕ) L (project (ξ := ξ)) .stoup L := by
  have g := EffGens.std SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1 SSA.Std.localActD16
    specs_valid (eff ℕ) (eff_actValid ℕ)
  exact SSA.Ref.CDerOn.sem_pool_runs SSA.Std.equivariantD16 SSA.Std.noInventD16 Heap.w1
    SSA.Std.localActD16 specs_valid g (by simp [rules]) (by simp [rules])
    (by simp [rules]) (by simp [rules]) (by simp [rules]) (projection (ξ := ξ) L false)

-- The order instance retains its two global determinacy premises, even for this rule set.
example (hs : DetSeq (thr ℕ)) (hl : DetLoop (thr ℕ)) :
    CEqLabRuns (SSA.SC.Std.poolEqRuns ℕ) L (project (ξ := ξ)) .stoup L :=
  SSA.SC.Std.CDerOn.soundOrder_std hs hl (by simp [rules]) (by simp [rules])
    (by simp [rules]) (by simp [rules]) (projection (ξ := ξ) L true)

-- RA interprets typings. This projection needs the judgment to be a typing.
example (hs : DetSeq (thr ℕ)) (hl : DetLoop (thr ℕ))
    {j : CJudg (thr ℕ) (eff ℕ)} (ty : j.IsTy) (h : Der j) :
    CJudg.RSafe (RAV.overT ℕ) j :=
  SSA.Ref.CDerOn.rsafe_ty_order (RAV.overT ℕ) (fun _ => SSA.SC.Std.poolEqRuns ℕ)
    specs_valid (eff_actValid ℕ) not_blocked hs hl (by simp [rules]) (by simp [rules])
    (by simp [rules]) (by simp [rules]) (by simp [rules]) (by simp [rules]) ty h

#print axioms SSA.Ref.CDerOn.soundInRuns
#print axioms SSA.Ref.CDerOn.soundInOrder
#print axioms SSA.SC.Std.CDerOn.soundOrder_std
#print axioms SSA.RAV.sound_ra_order_std

end

end SSA.AuthorSoundRunsTest
