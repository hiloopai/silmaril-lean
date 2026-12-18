module

public import Silmaril.SSA.StageReader.Heads.Thms
public import Silmaril.SSA.StageReader.Labels.Thms
public import Silmaril.SSA.KrishnaswamiPEKnown.Thread.PoolSidesPEGiven.Thms
import Silmaril.Proofs.SSA.StageReader.Moves

/-! Matching one transition of Neel Krishnaswami’s lazy suffix.
See `docs/ssa/ssa-v2/comparisons/stage-reader.md`. -/

public section

universe u

namespace SSA.Pool.StageReader

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Ve2a996fe.SC.Pool.Env (lazy)
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml X Z Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X] [Nominal 𝔸 Z] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {G D : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {R : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}
  {T : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

variable {d : X → Tree (thrSigF 𝔸 Fml S).R Z}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid R F).Q}
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (lazy M sem E G hid R F).Q} {b : Bool}

/-- A child step can be taken after reading the child by any tree continuation. -/
theorem step (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (st : (sys M sem (lazy M sem E G hid R F)).step u u') :
    ∃ v', (sys M sem (lazy M sem E G hid T F)).step v v' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' :=
  Proofs.step h st

/-- Reading the children enables no new child step at a state with an empty suffix. -/
theorem step_back (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (st : (sys M sem (lazy M sem E G hid T F)).step v v') :
    ∃ u', (sys M sem (lazy M sem E G hid R F)).step u u' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' :=
  Proofs.step_back h st

/-- An observer move survives reading with exactly the same mark. -/
theorem move (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (mv : (sys M sem (lazy M sem E G hid R F)).move u b u') :
    ∃ v', (sys M sem (lazy M sem E G hid T F)).move v b v' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' :=
  Proofs.move h mv

/-- Each move of the observer after reading comes from one move with the same mark. -/
theorem move_back (h : Reading M sem (lazy M sem E G hid R F) d u v)
    (mv : (sys M sem (lazy M sem E G hid T F)).move v b v') :
    ∃ u', (sys M sem (lazy M sem E G hid R F)).move u b u' ∧
      Reading M sem (lazy M sem E G hid R F) d u' v' :=
  Proofs.move_back h mv

end SSA.Pool.StageReader
