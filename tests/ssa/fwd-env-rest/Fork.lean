module

import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Thms

/-! Independent formalization of Neel Krishnaswami's fork example at aadc952f
against the historical forward relation at f0941925. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.Vf0941925.SC.Pool.OldMake

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] unitWorld unitSep partSep tokSep

/-- The same historical start admits both marked real forks. Only 2 has a lazy target. -/
theorem paired :
    FwdHyp M sem E id own ∅ Rs F id d Jr ∧
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩ (start old) (D, rd, q old) lazyStart ∧
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) (q old) ∅ {1} .quiet true (q (newOld 1)) ∧
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) (q old) {2} {2} .quiet true (q (newOld 2)) ∧
    (∀ D', ¬ SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true (D', rd, q (newOld 1)) lazyStart) ∧
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true
      (D ∪ {2} ∪ supp (𝔸 := ℕ) (emp : P).1, rd, q (newOld 2)) lazyStart ∧
    ¬ FwdEnvOldMakeOk M sem E id own ∅ Rs F id d Jr := by
  refine ⟨hyp, related, ?_, ?_, noTarget, freshTarget, oldMake_false⟩
  · simpa only [Finset.sdiff_self] using realMove (a := 1) (by decide)
  · have h : ({2} \ {1} : Finset ℕ) = {2} := by decide
    simpa only [h] using realMove (a := 2) (by decide)

/-- The proposed exclusion of round keys already fails at the start. -/
theorem excluded : ¬ Disjoint rd.pool.dom old.free := by
  change ¬ Disjoint ({1} : Finset ℕ) {1}
  simp

end
end SSA.Vf0941925.SC.Pool.OldMake
