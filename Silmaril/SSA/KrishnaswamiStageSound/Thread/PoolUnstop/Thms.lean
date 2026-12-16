module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnstop.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.Thread.PoolUnstop

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolUnstop.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

section Lift

variable {a : 𝔸} {Q : Fml} {ca : Tree (thrSigF 𝔸 Fml S).R X} {pq : Part 𝔸 W Fml}
  {ρ ρ' τ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} {B N : Finset 𝔸}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
/-- **A move beside the pool before the `stop` is a move beside the pool after it**, if the part of
the environment has no handle of `a` and composes with the run token of `a`. -/
theorem Move.restop {l : MvLbl 𝔸 W Fml X} {τ' : Cfg 𝔸 S W Fml X} (hm : Move sem τ g l τ' g')
    (hU : Unst a Q ca pq ρ τ) (hg : g.2.1.val a = none) (htok : ∃ y, Join (runTok W a Q) g y) :
    ∃ ρ', Move sem ρ g l ρ' g' ∧ Unst a Q ca pq ρ' τ' :=
  Move.proof_restop hm hU hg htok

end Lift

end Pool

end SSA
