module

public import Silmaril.SSA.StageOccupied.Defs
public import Silmaril.SSA.KrishnaswamiForwardNames.StandIns.PoolLazyS4Inv.Defs
import Silmaril.Proofs.SSA.StageOccupied.Preserve

/-! Preservation of the fragment along Neel Krishnaswami's lazy system. -/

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

variable {p p' : Cfg 𝔸 S W Fml Z} {lab : MvLbl 𝔸 W Fml Z} {g g' : Part 𝔸 W Fml}

variable {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem preserve (no : NoNode E) (start : Local l)
    (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc v) : Local v :=
  Proofs.preserve no start edge

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Z] [Nominal 𝔸 Zr] in
theorem target (h : Bare p) : LocalTarget θ p lb :=
  Proofs.target h

theorem copy (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (nil : l.2.1.toTbl = Tbl.nil) : CopyKept θ pre x σ σ' :=
  Proofs.copy h nil

theorem excluded (h : FwdAtW M sem E own G Rs F τz d θ pre gh x (D, σ, q) l)
    (nil : l.2.1.toTbl = Tbl.nil) :
    SSA.V96c4f21a.SC.Pool.NoExp sem l.2.1 ((SSA.SC.Pool.Env.liberal M sem E F).part x.env) x :=
  Proofs.excluded h nil

end SSA.Pool.StageOccupied
