module

public import Silmaril.SSA.KrishnaswamiLoopRuns.Thread.PoolLoopCong3.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolGuess.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolGuess.lean
   Revision 5681a2c5c2862dfde90b9e54086289850220bc8f.
   See docs/ssa/ssa-v2/comparisons/krishnaswami-loop-runs.md. -/

/-! Agreement through a common prefix and simulation when feedback is impossible. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' X X' Y Z Z' : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 A']
  [Nominal 𝔸 X] [Nominal 𝔸 X'] [Nominal 𝔸 Y] [Nominal 𝔸 Z] [Nominal 𝔸 Z'] {M : Machine 𝔸 S W}

/-- Every reachable configuration has an empty outbox. -/
def NoOut (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (E₁ : Env 𝔸 W Fml X)
    (u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E₁.Q) : Prop :=
  (sys M sem E₁).Always (fun w => ∀ s, w.2.1.out.val s = none) u

end Pool

end SSA
