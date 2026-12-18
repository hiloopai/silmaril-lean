module

public import Silmaril.SSA.StageReader.Moves.Thms

/-! Independent proofs for Neel Krishnaswami's loop stage. -/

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

namespace Proofs

theorem sim (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    Sys.Sim (sys M sem (lazy M sem E G hid R F)) (sys M sem (lazy M sem E G hid T F))
      (Reading M sem (lazy M sem E G hid R F) d) := by
  refine ⟨fun _ _ _ h s => step h s, ?_, fun _ _ h => h.bot_iff.mp⟩
  intro _ _ b _ h mv
  obtain ⟨v, go, rel⟩ := move (T := T) h mv
  exact ⟨b, v, go, id, rel⟩

theorem sim_back (d : X → Tree (thrSigF 𝔸 Fml S).R Z) :
    Sys.Sim (sys M sem (lazy M sem E G hid T F)) (sys M sem (lazy M sem E G hid R F))
      (fun v u => Reading M sem (lazy M sem E G hid R F) d u v) := by
  refine ⟨fun _ _ _ h s => step_back h s, ?_, fun _ _ h => h.bot_iff.mpr⟩
  intro _ _ b _ h mv
  obtain ⟨u, go, rel⟩ := move_back h mv
  exact ⟨b, u, go, id, rel⟩

theorem Reading.inf_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (sys M sem (lazy M sem E G hid R F)).Inf u ↔ (sys M sem (lazy M sem E G hid T F)).Inf v := by
  exact ⟨(sim d).inf h, (sim_back d).inf h⟩

theorem Reading.div_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (sys M sem (lazy M sem E G hid R F)).Div u ↔ (sys M sem (lazy M sem E G hid T F)).Div v := by
  exact ⟨(sim d).div h, (sim_back d).div h⟩

theorem Reading.empty_read (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    EmptySuffix M sem (lazy M sem E G hid T F) v := by
  intro w path
  obtain ⟨s, -, read⟩ := (sim_back d).reach h path
  have empty : s.2.1.out = FMap.empty := read.empty _ (Sys.Reach.refl s)
  exact FMap.eq_empty_of_dom (by rw [read.pool.out.dom_eq, empty, FMap.dom_empty])

theorem Reading.safe_reach_iff (h : Reading M sem (lazy M sem E G hid R F) d u v) :
    (∀ w, (sys M sem (lazy M sem E G hid R F)).Reach u w → SafeActs M w.2.1) ↔
      (∀ w, (sys M sem (lazy M sem E G hid T F)).Reach v w → SafeActs M w.2.1) := by
  constructor
  · intro safe w path
    obtain ⟨s, past, read⟩ := (sim_back d).reach h path
    exact read.safe_iff.mp (safe s past)
  · intro safe w path
    obtain ⟨s, past, read⟩ := (sim (T := T) d).reach h path
    exact read.safe_iff.mpr (safe s past)

end Proofs
end SSA.Pool.StageReader
