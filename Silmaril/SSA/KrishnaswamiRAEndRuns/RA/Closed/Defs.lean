module

public import Silmaril.SSA.Krishnaswami9BA.RA.Closed.Thms
public import Silmaril.SSA.KrishnaswamiClosedRuns.Thread.PoolAdequacy.Thms
public import Silmaril.SSA.KrishnaswamiRAEndRuns.RA.Forward.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Closed.lean
   Revision ccc6d3b1faa9648dbc227b94780c371d2d76cc27. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA

open Nom SepAlg
open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Pool _root_.SSA.SC.Pool

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [Nominal 𝔸 X] {R : Over M Mem} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X}

/-- The returned main thread owns a current part disjoint from each framed submemory. -/
def RDone (R : Over M Mem) (sem : Fml → Set (Part 𝔸 W Fml)) (g : Part 𝔸 W Fml) (t₀ : 𝔸)
    (σ : Cfg 𝔸 S W Fml X) (x : X) (V : RA.View 𝔸) (m : Mem) : Prop :=
  ∃ (pm f : Mem) (τ τz : Tok 𝔸 Fml), FitsAt sem σ g (R.erase m, τz) ∧
    σ.pool.val t₀ = some (Tree.ret x, ((R.erase pm, τ) : Part 𝔸 W Fml)) ∧ Join pm f m ∧
    R.Cur V pm ∧ ∀ q, Sub q m → Sub (R.erase q) g.1 → Sub q f

end RAV

end SSA
