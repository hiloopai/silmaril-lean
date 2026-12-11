module

public import Silmaril.Logic.Lem.Library.Collections.Client.MapClaims.Source
import all Silmaril.Logic.Lem.Library.Collections.Client.MapClaims.Source
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Standard.Carriers

/-! # Counterexamples to the two original universal assertions -/

public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.MapClaims.Proofs
open Elaboration
open scoped Shallow

variable (t : Surface.Target) (on : t = .hol ∨ t = .isabelle)

noncomputable section

private def bools := lem_standard% booleans .hol with Standard.fullPredicates
private def conj : Bool → Bool → Bool :=
  lem_at% (lem_export% bools.development ["Bool", "&&"] ⟨0, .arr .bool (.arr .bool .bool)⟩) []

private theorem left_false (x : Bool) : conj false x = false := by cases x <;> lem_rfl

open Classical in
private theorem reject {α : Type} (P : α → Bool) (x : α) (hx : P x = false) :
    decide (∀ y, P y = true) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun h => Bool.noConfusion (hx.symm.trans (of_decide_eq_true h x))

-- Expose the two universal predicates at the chosen witnesses. At the
-- leaf, keep the right operand of the source conjunction abstract.
-- This builds applications of reject and left_false. The kernel checks
-- conversion to the *whole* named result, including the left operand.
open Lean Meta Elab Tactic in
private meta def refuteAll (b : Expr) (args : List (Name × Expr)) : MetaM Expr := do
  match args with
  | [] =>
    let .ok v := Kernel.whnf (← getEnv) (← getLCtx) b | throwError "no test"
    unless v.isAppOfArity ``Bool.rec 5 do throwError "expected Boolean decision"
    return mkApp (mkConst ``left_false) v.getAppArgs[3]!
  | (type, arg) :: rest =>
    let .ok (.proj _ 0 d) := Kernel.whnf (← getEnv) (← getLCtx) b | throwError "expected decide"
    let some (.forallE _ _ test _) := d.getAppArgs.back? | throwError "expected universal"
    let some (_, p, _) := test.eq? | throwError "expected Boolean test"
    let pred := mkLambda `x .default (mkConst type) p
    let sub ← refuteAll (p.instantiate1 arg) rest
    return mkApp4 (mkConst ``reject) (mkConst type) pred arg sub

open Lean Meta Elab Tactic in
private meta def proveFalse (bad : Bool) : TacticM Unit := do
  let some (_, b, _) := (← getMainTarget).eq? | throwError "expected equality"
  let pf ← refuteAll b [(``Nat, mkNatLit 0), (``Bool, toExpr bad)]
  (← getMainGoal).assign pf

private theorem hol0 : result .hol (.inl rfl) false = false := by run_tac proveFalse false
private theorem isa0 : result .isabelle (.inr rfl) false = false := by run_tac proveFalse false
private theorem hol2 : result .hol (.inl rfl) true = false := by run_tac proveFalse true
private theorem isa2 : result .isabelle (.inr rfl) true = false := by run_tac proveFalse true

variable (bad : Bool)

theorem refuted : result t on bad = false := by
  rcases on with rfl | rfl <;> cases bad
  · exact hol0
  · exact hol2
  · exact isa0
  · exact isa2

private theorem concrete {w : World} (q : Obligation w) (h : q.concrete?.isSome) :
    q.sentence.holds (Development.runtime w) ↔ (q.concrete?.get h).run = true := by
  obtain ⟨k, kind, e, ns, o, (a | b), ext⟩ := q
  · exact Development.concrete_iff ⟨k, kind, e, ns, o, a, ext⟩
  · cases h

theorem not_holds : ¬ (goal t on bad).Holds := by
  intro h
  have eq : result t on bad = true := (concrete _ _).mp h
  exact Bool.noConfusion ((refuted t on bad).symm.trans eq)

end
end Silmaril.Logic.Lem.Library.Collections.Client.MapClaims.Proofs
