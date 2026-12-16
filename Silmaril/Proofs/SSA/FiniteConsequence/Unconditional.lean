module

public import Silmaril.SSA.FiniteConsequence.Separation

/-! # An ordinary relational countermodel to the unguarded rewrite -/

public section

namespace Silmaril.Proofs.SSA.FiniteConsequence

open CategoryTheory _root_.SSA _root_.SSA.TypeModel Silmaril.SSA.SameBaseConsequence.Orbit
open Silmaril.SSA.FiniteConsequence.Freeze

universe u

private def raw (x : Argument) : PUnit.{u+1} × Count.{u} → Set (PUnit.{u+1} ⊕ Count.{u}) :=
  fun p => {if ((coordinate 1).interp.interpP x p).down = 1 then .inl .unit else .inr ⟨p.2.down + 1⟩}

private theorem eval (x : Argument) : (coordinate.{u} 1).interp.interp (body x) = raw x := by
  rw [body_eval, call_eval]
  change Rel.bind (Rel.pure fun p => exitAt 1 ((coordinate 1).interp.interpP x p))
    (Rel.pure (route (fun n : Count.{u} => ⟨n.down + 1⟩))) = _
  rw [Rel.pure_bind]
  funext p
  simp only [Rel.pure, exitAt, raw]
  split <;> rfl

private theorem returns : Rel.Run (raw.{u} current) .unit ⟨0⟩ .unit := by
  apply Rel.Run.step (a' := ⟨1⟩)
  · simp only [raw, current, Interp.interpP, Interp.var_z]; rfl
  · apply Rel.Run.done
    simp only [raw, current, Interp.interpP, Interp.var_z]; rfl

private theorem never_returns (n : Count.{u}) (b : PUnit.{u+1}) :
    ¬ Rel.Run (raw initial) .unit n b := by
  intro h
  induction h with
  | done t =>
    simp only [raw, initial, Interp.interpP] at t
    cases t
  | step _ _ ih => exact ih

theorem coordinate_refutes : ¬ (categorical (Type u)).Sat (coordinate 1) rewrite := by
  intro h
  have e := (sat_rewrite (coordinate 1).interp).mp h
  rw [program_eval, program_eval, eval, eval] at e
  simp only [input, numeral, Interp.interpP] at e
  have eq := congrFun e PUnit.unit
  exact never_returns ⟨0⟩ .unit ((Set.ext_iff.mp eq PUnit.unit).mp returns)

end Silmaril.Proofs.SSA.FiniteConsequence
