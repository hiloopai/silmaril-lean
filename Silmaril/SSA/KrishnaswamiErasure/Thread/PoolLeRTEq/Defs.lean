module

public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRCut.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeRCong.Thms
public import Silmaril.SSA.KrishnaswamiErasure.Thread.PoolLeRFork.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyInf.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLeRTEq.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

/-! ## Where a state is stuck, renamed -/

/-- Where the state `u` of a pool beside `E` is stuck, the state `v` is, renamed by a permutation that
fixes `G`.  A dead state is dead with some names known: which, does not matter (`dead_names`). -/
def StuckLe (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E : Env 𝔸 W Fml X)
    [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) : Prop :=
  ∀ u', (sys M sem E).Reach u u' → u'.2.1.pool.dom ≠ ∅ →
    (∃ Dd, (sys M sem E).Dead (Dd, u'.2.1, u'.2.2)) →
    ∃ (π : FinPerm 𝔸) (v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q),
      (∀ a ∈ G, π a = a) ∧ (sys M sem E).Reach v v' ∧ v'.2.2 = π • u'.2.2 ∧
        v'.2.1.pool.dom ≠ ∅ ∧ ∃ Dd, (sys M sem E).Dead (Dd, v'.2.1, v'.2.2)

end Pool

end SSA
