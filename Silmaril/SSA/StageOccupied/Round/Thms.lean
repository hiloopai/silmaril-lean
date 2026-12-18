module

public import Silmaril.SSA.StageOccupied.Defs
import Silmaril.Proofs.SSA.StageOccupied.Round

/-! The visible round of Neel Krishnaswami's lazy observer. -/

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

variable {p p' : Cfg 𝔸 S W Fml Z} {t : 𝔸} {g : Part 𝔸 W Fml}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Z] in
theorem bareStep (bare : Bare p) (codes : Codes p) (edge : Step M sem p g t B N p') :
    Bare p' ∧ Codes p' :=
  Proofs.bareStep bare codes edge

variable {v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs F).Q}

theorem fragment_step (h : Fragment l) (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).step l v) :
    Fragment v :=
  Proofs.fragment_step h edge

theorem fragment_move (no : NoNode E) (h : Fragment l)
    (edge : (sys M sem (Env.lazyOf M sem E G Rs F)).move l acc v) : Fragment v :=
  Proofs.fragment_move no h edge

theorem fragment_reach (no : NoNode E) (h : Fragment l)
    (path : (sys M sem (Env.lazyOf M sem E G Rs F)).Reach l v) : Fragment v :=
  Proofs.fragment_reach no h path

end SSA.Pool.StageOccupied
