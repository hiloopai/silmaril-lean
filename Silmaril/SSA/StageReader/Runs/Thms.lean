module

public import Silmaril.SSA.StageReader.Moves.Thms
import Silmaril.Proofs.SSA.StageReader.Runs

/-! Transferring a run through the tree reader in Neel Krishnaswami’s lazy system.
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
  {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (lazy M sem E G hid R F).Q}

/-- Forward simulation into a lazy system with any continuation relation at the read type. -/
theorem sim (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    Sys.Sim (sys M sem (lazy M sem E G hid R F)) (sys M sem (lazy M sem E G hid T F))
      (Reading M sem (lazy M sem E G hid R F) d) :=
  Proofs.sim d

/-- Backward simulation on the same pairs. The empty suffix premise is on the original system. -/
theorem sim_back (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    Sys.Sim (sys M sem (lazy M sem E G hid T F)) (sys M sem (lazy M sem E G hid R F))
      (fun v u => Reading M sem (lazy M sem E G hid R F) d u v) :=
  Proofs.sim_back d

/-- Existence of an infinite run with infinitely many marked moves agrees. -/
theorem Reading.inf_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (sys M sem (lazy M sem E G hid R F)).Inf u ↔ (sys M sem (lazy M sem E G hid T F)).Inf v :=
  Proofs.Reading.inf_iff h

/-- Divergence by steps alone agrees, including reaching bottom. -/
theorem Reading.div_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (sys M sem (lazy M sem E G hid R F)).Div u ↔ (sys M sem (lazy M sem E G hid T F)).Div v :=
  Proofs.Reading.div_iff h

/-- Every state reachable in the read system also has an empty round outbox. -/
theorem Reading.empty_read (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    EmptySuffix M sem (lazy M sem E G hid T F) v :=
  Proofs.Reading.empty_read h

/-- Safety of all reachable model actions is preserved and reflected. -/
theorem Reading.safe_reach_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (∀ w, (sys M sem (lazy M sem E G hid R F)).Reach u w → SafeActs M w.2.1) ↔
      (∀ w, (sys M sem (lazy M sem E G hid T F)).Reach v w → SafeActs M w.2.1) :=
  Proofs.Reading.safe_reach_iff h

end SSA.Pool.StageReader
