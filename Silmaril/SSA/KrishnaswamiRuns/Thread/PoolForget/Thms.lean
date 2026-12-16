module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolForget.Thms
public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolInv.Thms
import Silmaril.Proofs.SSA.KrishnaswamiRuns.Thread.PoolForget

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolForget.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

section Sims

variable {E : Env 𝔸 W Fml X}

/-- **The invariant of the simulations, with more names known.**  There are fewer runs, and fewer
faults. -/
theorem Sound.mono {D D' : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}
    (h : Sound M sem E (D, σ, q)) (hD : D ⊆ D') : Sound M sem E (D', σ, q) :=
  Sound.proof_mono h hD

end Sims

end Pool

end SSA
