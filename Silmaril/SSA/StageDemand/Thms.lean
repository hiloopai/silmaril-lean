module

public import Silmaril.SSA.StageDemand.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Thms
import Silmaril.Proofs.SSA.StageDemand.Waiting

/-! When an observer needs a result to mark, Neel Krishnaswami's lazy layer
can prevent the very first mark. See `docs/ssa/ssa-v2/comparisons/stage-demand.md`. -/

public section

universe u

namespace SSA.Pool.StageDemand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Ve2a996fe.SC.Pool.Env (lazy)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y Z : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop} {U : Set E.Q}
  {G : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {R : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- Even the two moves through a late binding state preserve the wait and are unmarked. -/
theorem WaitsForResult.move (wait : WaitsForResult E F U)
    {x x' : (lazy M sem E G hid R F).Q} {l : MvLbl 𝔸 W Fml Z} {B N : Finset 𝔸} {b : Bool}
    (hx : (lzOf x).env ∈ U) (act : (lazy M sem E G hid R F).move x B N l b x') :
    (lzOf x').env ∈ U ∧ b = false :=
  Proofs.WaitsForResult.move wait hx act

variable {u v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (lazy M sem E G hid R F).Q}

/-- Arbitrary pool steps and lazy events cannot reach a first marked move. -/
theorem WaitsForResult.no_mark (wait : WaitsForResult E F U) (hu : (lzOf u.2.2).env ∈ U)
    (path : (sys M sem (lazy M sem E G hid R F)).Reach u v) :
    ¬ ∃ w, (sys M sem (lazy M sem E G hid R F)).move v true w :=
  Proofs.WaitsForResult.no_mark wait hu path

/-- A waiting observer rules out infinite marks independently of the round pool. -/
theorem WaitsForResult.not_inf (wait : WaitsForResult E F U) (hu : (lzOf u.2.2).env ∈ U) :
    ¬ (sys M sem (lazy M sem E G hid R F)).Inf u :=
  Proofs.WaitsForResult.not_inf wait hu

variable {A : Type u} [Nominal 𝔸 A]
  {Rs : Y ⊕ A → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

/-- Neither an initially open gate nor an arbitrary gate exception restores marks. -/
theorem WaitsForResult.not_gated_inf (wait : WaitsForResult E F U)
    {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml (Y ⊕ A)} {x : (lazy M sem E G hid Rs F).Q}
    (hx : (lzOf x).env ∈ U) (ok : (lazy M sem E G hid Rs F).Q → Prop) (flag : Bool) :
    ¬ Infs M sem ((lazy M sem E G hid Rs F).gate ok) D σ (x, flag) :=
  Proofs.WaitsForResult.not_gated_inf wait hx ok flag

end SSA.Pool.StageDemand
