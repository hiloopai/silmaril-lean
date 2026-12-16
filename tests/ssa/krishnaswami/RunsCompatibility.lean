module

import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
import Silmaril.SSA.Refinement.NoFault.Bridge.Faults.Thms

/-! Compare Krishnaswami’s invariant with the independent Silmaril no-fault domain. -/

open SSA Nom Pool
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W Fml X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

example (hW : NomSepAlg.W1 𝔸 W) (hK : Known E u.1 u.2.1 u.2.2)
    (hF : Fits sem u.2.1 (E.part u.2.2)) :
    Pool.Sound M sem E u ↔ Refinement.NoFault.Free M sem E u := by
  rw [Refinement.NoFault.free_iff_no_lFault]
  exact ⟨fun h v run => (h v run).nofault, Pool.Sound.of_known hW hK hF⟩
