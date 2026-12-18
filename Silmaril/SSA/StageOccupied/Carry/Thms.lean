module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Carry

/-! The private run tokens are preserved through Neel Krishnaswami's actual lazy moves. -/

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
  {x : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)}
  {B N : Finset 𝔸}
  {l : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q} {acc : Bool}

variable {y : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {lab : MvLbl 𝔸 W Fml Z}

theorem carry (no : NoNode E) {u v : (Env.lazyOf M sem E G Rs F).Q}
    (start : Inner (M := M) (sem := sem) (G := G) (Rs := Rs) (F := F) u)
    (noTok : ∀ a y p o, lab = .cont a y p o → o = none)
    (edge : (Env.lazyOf M sem E G Rs F).move u B N lab acc v) :
    Inner (M := M) (sem := sem) (G := G) (Rs := Rs) (F := F) v ∧ lab.made = ∅ :=
  Proofs.carry no start noTok edge

end SSA.Pool.StageOccupied
