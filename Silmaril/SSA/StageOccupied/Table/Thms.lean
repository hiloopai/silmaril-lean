module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Table

/-! Private names across Neel Krishnaswami's split tables. Independent extension. -/

public section

universe u

namespace SSA.Pool.StageOccupied

open Nom SepAlg
open SSA.Vf590ad4c.SC.Pool (FwdAtW FwdAt FwdMoveTo)
open SSA.Vc314fd3e.SC.Pool (FwdHyp)
open SSA.SC.Pool (LibSt)
open SSA.Ve2a996fe.SC.Pool hiding FwdAt FwdMoveTo
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z Zr : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Zr] {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {fz : Z → Y} {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {τz : Zr → Z} {d : Zr → Tree (thrSigF 𝔸 Fml S).R Y} {Jr : Zr → Part 𝔸 W Fml → Prop}
  {θ : FinPerm 𝔸} {pre : List (𝔸 × 𝔸)} {gh : BkGh 𝔸}
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {D B N : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Zr} {q q' : (Env.goOn M sem E F d).Q}
  {lb : MvLbl 𝔸 W Fml Zr} {z : Part 𝔸 W Fml}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

theorem lock (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) {k : 𝔸} {v} (has : σ.lk.val k = some v)
    (off : l.2.1.lk.val (θ k) = none) :
    θ k ∈ x.pool.lk.dom ∧ θ k ∈ x.priv ∧ (bdPerm pre)⁻¹ (θ k) = θ k :=
  Proofs.lock h occ has off

theorem thread (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (occ : q.1.pool ≠ FMap.empty) {a : 𝔸} {v} (has : σ.th.val a = some v)
    (off : l.2.1.th.val (θ a) = none) :
    x.pool.th.val (θ a) ≠ none ∧ θ a ∈ x.priv ∧ (bdPerm pre)⁻¹ (θ a) = θ a :=
  Proofs.thread h occ has off

end SSA.Pool.StageOccupied
