module

public import Silmaril.SSA.KrishnaswamiFwdEnvRest.Comparison.Defs
import Silmaril.Proofs.SSA.KrishnaswamiFwdEnvRest.Comparison

/-! Independent formalization of Neel Krishnaswami's fork example at aadc952f
against the historical forward relation at f0941925. See
`docs/ssa/ssa-v2/krishnaswami-fwd-env-rest.md` and `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Vf0941925.SC.Pool.OldMake

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve2a996fe.SC.Pool
open _root_.SSA.V15c66f83.SC.Pool
open scoped Pointwise ProdAlg

noncomputable section

attribute [local instance] unitWorld unitSep partSep tokSep

/-- The empty heap model satisfies every historical forward hypothesis. -/
theorem hyp : FwdHyp M sem E id own ∅ Rs F id d Jr :=
  Proofs.hyp

/-- Free key 1 is also a round thread key in this related start. -/
theorem related :
    SSA.V0ec8184a.SC.Pool.FwdAt M sem E own ∅ Rs F id d 1 [] ⟨∅⟩ (start old) (D, rd, q old) lazyStart :=
  Proofs.related

/-- A fork by the old parent makes the child externally only if it was not free. -/
theorem realMove {a : ℕ} (ha : a ≠ 0) :
    BsEnv sem (SSA.SC.Pool.Env.liberal M sem E F) (q old) ({a} \ {1}) {a} .quiet true (q (newOld a)) :=
  Proofs.realMove ha

/-- An old fork of fresh name 2 keeps the free set. Krishnaswami's theorem supplies
the marked move and an unmarked path ending in a related state. -/
theorem freshTarget :
    SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true
      (D ∪ {2} ∪ supp (𝔸 := ℕ) (emp : P).1, rd, q (newOld 2)) lazyStart :=
  Proofs.freshTarget

/-- Every permutation carries the collision to the same key in both pools. -/
theorem noTarget (D' : Finset ℕ) :
    ¬ SSA.V0ec8184a.SC.Pool.FwdMoveTo M sem E own ∅ Rs F id d 1 D true (D', rd, q (newOld 1)) lazyStart :=
  Proofs.noTarget D'

/-- Neel Krishnaswami's fork collision refutes the historical OldMake obligation. -/
theorem oldMake_false : ¬ FwdEnvOldMakeOk M sem E id own ∅ Rs F id d Jr :=
  Proofs.oldMake_false

end
end SSA.Vf0941925.SC.Pool.OldMake
