module

public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolLocalFirst.Thms
public import Silmaril.SSA.KrishnaswamiStageSound.Thread.PoolAdvanceRun.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLocalFirst.lean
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

/-- What the pool `σ` shows beside `E`, it shows after steps of the thread `s` alone along `c`, by which `s`
comes to `k y` for some `y`, up to a renaming that fixes the names known.  What a finite run shows: it comes to
a state in `Φ`, and diverges there if `d`; here `Φ` is of states with no thread at an action of the
model (`Cfg.NoAct`), or of the states of the environment only, and of these only if `d`.  And an
infinite run. -/
def RunsFirstNoAct {Y : Type u} (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (s : 𝔸) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (q : E.Q) (c : Tree (thrSigF 𝔸 Fml S).R Y)
    (k : Y → Tree (thrSigF 𝔸 Fml S).R X) : Prop :=
  (∀ (Φ : Cfg 𝔸 S W Fml X × E.Q → Prop) (d : Bool),
    (∀ σ' q', Φ (σ', q') → σ'.NoAct ∨ ∀ σ'', Φ (σ'', q')) →
    (d = true → ∀ σ' σ'' q', Φ (σ', q') → Φ (σ'', q')) →
    (sys M sem E).Fin (fun w => Φ w.2) d (D, σ, q) →
    ∃ (D' : Finset 𝔸) (y : Y) (p' : Part 𝔸 W Fml),
      TRun M sem E s k c (D, σ, q) y (D', σ.setThr s (k y) p', q) ∧
      (sys M sem E).Fin (fun w => ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ Φ (π • w.2)) d
        (D', σ.setThr s (k y) p', q)) ∧
  ((sys M sem E).Inf (D, σ, q) →
    ∃ (D' : Finset 𝔸) (y : Y) (p' : Part 𝔸 W Fml),
      TRun M sem E s k c (D, σ, q) y (D', σ.setThr s (k y) p', q) ∧
      (sys M sem E).Inf (D', σ.setThr s (k y) p', q))

end Pool

end SSA
