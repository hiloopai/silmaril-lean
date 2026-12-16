module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Defs
import Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults.Local

/-! # Decompose an abortive fault along the outer CFG transfers -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope Silmaril.SSA.IndexedLambdaSSA.Flat.Infinite
open Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
open LambdaSSA.Semantics (Env)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b e n : Nat}
  {instr : Φ → Value α → σ → Value α → σ → Prop}
  {faults : Φ → Value α → σ → σ → Prop} {env : Env α} {s m t : σ}
  {entry : LambdaSSA.Region Φ} {rows : Fin b → LambdaSSA.Region Φ} {x : Point α σ}

private theorem follow_inside {i : Nat} {a : Value α}
    (h : LambdaSSA.Semantics.Region.FollowFault instr faults env rows i a m t) : i < b := by
  cases h with | body hi _ | step hi _ _ => exact hi

private theorem follow_reaches {i : Nat} {a : Value α}
    (h : LambdaSSA.Semantics.Region.FollowFault instr faults env rows i a m t) :
    Reach (Next instr env entry rows s) (.block i a m) →
      ∃ x, Reach (Next instr env entry rows s) x ∧ FaultAt instr faults env entry rows s t x := by
  induction h using LambdaSSA.Semantics.Region.FollowFault.rec
      (motive_1 := fun _ _ _ _ _ => True) with
  | body hi h _ => exact fun reached => ⟨_, reached, hi, h⟩
  | step hi head tail ih =>
    exact fun reached => ih (reached.tail ⟨hi, follow_inside tail, head⟩)
  | _ => trivial

private def Pending (instr : Φ → Value α → σ → Value α → σ → Prop)
    (faults : Φ → Value α → σ → σ → Prop) (env : Env α)
    (entry : LambdaSSA.Region Φ) (rows : Fin b → LambdaSSA.Region Φ) (s t : σ) :
    Point α σ → Prop
  | .entry => LambdaSSA.Semantics.Region.Fault instr faults env (.cfg entry b rows) s t
  | .block i a m => LambdaSSA.Semantics.Region.FollowFault instr faults env rows i a m t

private theorem fold_prefix (h : Reach (Next instr env entry rows s) x) :
    Pending instr faults env entry rows s t x →
      LambdaSSA.Semantics.Region.Fault instr faults env (.cfg entry b rows) s t := by
  induction h with
  | refl => exact id
  | @tail x y _ step ih =>
    intro rest
    apply ih
    cases x with
    | entry =>
      cases y with
      | entry => exact step.elim
      | block => exact .cfg_follow step.2 rest
    | block =>
      obtain ⟨hi, jump⟩ := step
      cases y with
      | entry => exact jump.elim
      | block => exact .step hi jump.2 rest

theorem cfg_fault_iff :
    LambdaSSA.Semantics.Region.Fault instr faults env (.cfg entry b rows) s t ↔
      ∃ x, Reach (Next instr env entry rows s) x ∧ FaultAt instr faults env entry rows s t x := by
  constructor
  · intro h
    cases h with
    | cfg_entry h => exact ⟨.entry, .refl, h⟩
    | cfg_follow head tail => exact follow_reaches tail (.single ⟨follow_inside tail, head⟩)
  · rintro ⟨x, reached, stop⟩
    apply fold_prefix reached
    cases x with
    | entry => exact .cfg_entry stop
    | block => obtain ⟨hi, h⟩ := stop; exact .body hi h

theorem native_next (g : LambdaSSA.FiniteCFG Φ b e n) :
    Next instr env g.entry.erase (fun i => (g.block i).erase) s = NativeTransfer instr env g s := by
  funext x y
  cases x <;> cases y <;> rfl

theorem native_faultAt (g : LambdaSSA.FiniteCFG Φ b e n) :
    FaultAt instr faults env g.entry.erase (fun i => (g.block i).erase) s t x ↔
      NativeLocal instr (fun f a m => faults f a m t) env g s x := by
  cases x <;> simp only [FaultAt, At, NativeLocal, flat_probe]

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Flat.Faults
