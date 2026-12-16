module

public import Silmaril.SSA.KrishnaswamiB387.Thread.PoolShows.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiPoolLaws.Thread.PoolUntil.Thms
import Silmaril.Proofs.SSA.KrishnaswamiStageSound.Thread.PoolShows

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolShows.lean
   Revision e1f18b62aefa62af75276aac76d6e8d9d032bd37. See docs/ssa/ssa-v2/krishnaswami-stage-sound.md. -/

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
  {E : Env 𝔸 W Fml X}

variable [MulAction (FinPerm 𝔸) E.Q]

namespace ShLeB387

variable {u v w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {G G' D D' : Finset 𝔸}
  {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q}

/-- **A pool whose thread runs first is below a state that the pools after those steps are
below.** -/
theorem of_runsFirst_noAct {Y : Type u} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {k : Y → Tree (thrSigF 𝔸 Fml S).R X} (h : RunsFirstNoAct M sem E s D σ q c k) (hG : G ⊆ D)
    (hle : ∀ D₁ y p', TRun M sem E s k c (D, σ, q) y (D₁, σ.setThr s (k y) p', q) →
      ShLeB387 M sem E G (D₁, σ.setThr s (k y) p', q) v) : ShLeB387 M sem E G (D, σ, q) v :=
  proof_of_runsFirst_noAct h hG hle

end ShLeB387

end Pool

end SSA
