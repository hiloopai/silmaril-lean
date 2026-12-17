module

import Silmaril.SSA.RunDiscard.Thms
import Silmaril.SSA.KrishnaswamiPoolRunsRo.Std.EqPoolRunsRo.Thms
meta import Lean.Elab.Command
meta import Lean.Util.FoldConsts

/-! Clients of the standard instance and the earlier tree discard field
in Neel Krishnaswami's *ssa-v2*. -/

namespace SSA.RunDiscard.Test

open Nom Pool SepAlg Designated Designated.Ref Designated.SC.Std
open scoped Pointwise ProdAlg

noncomputable section

private abbrev M := (model ℕ).Mt
private abbrev T := thr ℕ
local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
private abbrev c := Standard.tree ℕ
private abbrev r : T.Tr PUnit := Tree.ret PUnit.unit

example : SSA.Ref.PoolRoLawsTrees T ∧ ¬ SSA.V3e4adae.Ref.PoolRoLawsTrees T :=
  ⟨SSA.SC.Std.poolRoLawsTrees_std, Standard.not_historical ℕ⟩

-- Every premise of the historical discard field at the empty part.
-- There is also a fitting start, so the comparison cannot hold vacuously.
example : HasStart (model ℕ).sig PUnit T.sem ∅ emp ∧
    supp (emp : Part ℕ (Heap ℕ) T.Fml) ⊆ (∅ : Finset ℕ) ∧
    Supports (↑(∅ : Finset ℕ) : Set ℕ) c ∧ RoR M T.sem ∅ c emp ∧
    ¬ M.Diverges (Tree.cut c) emp ∧
    ValidRuns M T.sem (fun _ => Set.univ) (fun _ => ∅) ∅ (Tree.bind c fun _ => r) emp ∧
    ValidRuns M T.sem (fun _ => Set.univ) (fun _ => ∅) ∅ r emp ∧
    ¬ EquivRet M T.sem ∅ (Tree.bind c fun _ => r) r emp := by
  have b := (Standard.tree_equiv_bot ℕ).1
  refine ⟨Standard.start ℕ, by simp [supp_emp], b.valid.sup, .inr b,
    cut_not_divergent (Standard.emptyInvariant ℕ) emp, ?_, ret_valid, Standard.not_discard ℕ⟩
  rw [show (Tree.bind c fun _ => r) = c from bind_unit _]
  exact b.valid

-- The continuation matters. The very same prefix can be discarded
-- before bottom, even though no return bounds the prefix.
example : EquivRet M T.sem ∅ (Tree.bind c fun _ => (⊥ : T.Tr PUnit)) ⊥ emp ∧
    ¬ ∃ e, LeRet M T.sem ∅ c (Tree.ret e) emp := by
  have b := (Standard.tree_equiv_bot ℕ).1
  have keep : (Tree.bind c fun _ => (⊥ : T.Tr PUnit)) = c := by
    unfold c Standard.tree lockThenBot newlockN
    erw [Tree.bind_node]
    refine congrArg _ (funext fun ℓ => ?_)
    unfold destroyN
    erw [Tree.bind_node]
    exact congrArg _ (funext fun _ => Tree.bot_bind _)
  have vc : ValidRuns M T.sem (fun _ => Set.univ) (fun _ => ∅) ∅
      (Tree.bind c fun _ => (⊥ : T.Tr PUnit)) emp := keep.symm ▸ b.valid
  have iff := discard_iff Heap.w1 (Model.mt_persAct SSA.Std.localActD16 Heap.w1)
    (Model.mt_equivariant SSA.Std.equivariantD16) (Model.mt_noInvent SSA.Std.noInventD16 Heap.w1)
    T.sem_smul (.inr b) vc b.valid'
  refine ⟨iff.mpr (.inr (LeR.refl b.valid')), ?_⟩
  rintro ⟨_, ret⟩
  exact LeRet.not_bot (Standard.start ℕ) ret b

-- Neither an empty frame nor a special choice of scheduler is needed.
example (w : Heap ℕ) :
    M.withSched.outPlus (run (St.init (Tree.bind c fun _ => r).forget)) w ≠
      M.withSched.outPlus (run (St.init r.forget)) w :=
  Standard.outPlus_ne ℕ w

end
end SSA.RunDiscard.Test

open Lean in
run_cmd do
  let env ← getEnv
  let old := `SSA.V3e4adae.Ref.PoolRoLawsTrees
  let current := `SSA.Ref.PoolRoLawsTrees
  for (n, owner) in [
    (old, `Silmaril.SSA.KrishnaswamiPoolRunsLaw.Historical.Discard.Defs),
    (current, `Silmaril.SSA.KrishnaswamiPoolRunsLaw.Conc.EqPoolRunsLaw.Defs),
    (`SSA.Pool.RoR, `Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Defs),
    (`SSA.SC.Std.poolRoLawsTrees_std, `Silmaril.SSA.KrishnaswamiPoolRunsRo.Std.EqPoolRunsRo.Thms)] do
    let some idx := env.getModuleIdxFor? n | throwError "Missing {n}"
    unless env.header.moduleNames[idx.toNat]! == owner do throwError "Unexpected owner of {n}"
  for (n, expected, excluded) in [
    (`SSA.RunDiscard.Standard.not_historical, old, current),
    (`SSA.SC.Std.poolRoLawsTrees_std, current, old)] do
    let refs := (← getConstInfo n).type.getUsedConstantsAsSet
    unless refs.contains expected && !refs.contains excluded do throwError "Wrong tree law in {n}"
