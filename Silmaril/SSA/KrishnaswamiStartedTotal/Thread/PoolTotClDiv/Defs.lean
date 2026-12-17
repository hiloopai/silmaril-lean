module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClInv.Defs

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Thread/PoolTotClDiv.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

@[expose] public section

universe u

namespace SSA.V5f8fd950.SC.Pool

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (TotClBelow ThrPost)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {lvl : Fml → ℕ}

/-- A thread has a hereditary stage at some reservation inside `D`. Its stop
post, with the lockset hidden, is compatible with the run token `o`. -/
def StageAt (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (D : Finset 𝔸)
    (o : Option Fml) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (α : Ordinal.{u}) :
    Prop :=
  ∃ (Q : PostT 𝔸 W Fml X) (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ),
    D₀ ⊆ D ∧ TotClO M sem lvl α Q Sp D₀ c p m O ∧
      StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) o

/-- Each live thread `t` has stage `Rk t` with its own part and run token. -/
def StageCl (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (Rk : 𝔸 → Ordinal.{u}) : Prop :=
  ∀ t c p, σ.pool.val t = some (c, p) → StageAt M sem lvl D (σ.tok.val t) c p (Rk t)

/-- Some live thread can justify its stage by run validity and refinement
of a prefix, with the upper composite at a strictly smaller stage. -/
def AtBelow (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (lvl : Fml → ℕ) (D : Finset 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (Rk : 𝔸 → Ordinal.{u}) : Prop :=
  ∃ (t : 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) (Q : PostT 𝔸 W Fml X)
    (Sp : PostP 𝔸 W Fml) (D₀ : Finset 𝔸) (m : WithTop ℕ) (O : Finset ℕ) (β : Ordinal.{u}),
    σ.pool.val t = some (c, p) ∧ D₀ ⊆ D ∧ β < Rk t ∧
      ValidRuns M sem (fun D' => {y | ∃ O', y ∈ Q O' D'}) (fun D' => {r | ∃ O', r ∈ Sp O' D'})
        D₀ c p ∧
      TotClBelow M sem (TotClO M sem lvl β) Q Sp D₀ c p m O ∧
      StopOk sem (fun D' => {r | ∃ O', r ∈ Sp O' D'}) (σ.tok.val t)

end SSA.V5f8fd950.SC.Pool
