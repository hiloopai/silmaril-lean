module

import Silmaril.SSA.IndexedLambdaSSA.Nested.Thms

/-! # Public clients of the nested lowering and trace comparisons -/

namespace Silmaril.SSA.IndexedLambdaSSA.Nested.Checks

open Silmaril.Isotope CategoryTheory
open LambdaSSA.Semantics (Env)
open Flat.Infinite (Point)

private def ix {n : Nat} : Spelling .mixed n := .indexed (.inr rfl)
private def unit : Expr .mixed Bool := .tuple ix Fin.elim0
private def env : Env Nat := fun n => .atom (n + 17)
private def yes (_ : Bool) (_ : Value Nat) (s : Nat) (v : Value Nat) (t : Nat) : Prop :=
  v = .atom 8 ∧ t = s + 1
private def noFault (_ : Bool) (_ : Value Nat) (_ _ : Nat) := False
private def noDiv (_ : Bool) (_ : Value Nat) (_ : Nat) := False

/-- The last of three arms enters an inner graph. In its block the
original capture lies under two payloads. Local lets at the jump site
must not replace it. Label one here targets the enclosing block. -/
private def inner : Region .mixed Bool :=
  .cfg (.let₁ unit (.br 0 (.var 0))) 1 (fun _ => .br 1 (.op true (.var 2)))

private def choice : Region .mixed Bool :=
  .matchSum ix (.inj ix (2 : Fin 3) unit)
    (fun i : Fin 3 => if i = 2 then inner else .br 1 (.op false unit))

private def result : Expr .mixed Bool :=
  .tuple (.binary (by decide)) (Fin.cases (.var 0) (fun _ => .var 1))

private def capture : Region .mixed Bool :=
  .cfg choice 1 (fun _ => .matchSum ix result (fun _ : Fin 1 => .br 1 (.var 0)))

private def row : Trace.Exchange Bool Nat := ⟨true, .atom 17, .atom 8⟩
private def tape := Trace.finite [row]
private def run := runs (Trace.replay tape) noFault noDiv

private theorem choose_last : run.region env choice = run.region (LambdaSSA.Semantics.extend env .unit) inner := by
  change ((Outcomes.ret (σ := Nat) (Value.unit : Value Nat)).bind (fun x => Outcomes.ret (Value.inr x)) |>.bind
    (fun x => Outcomes.ret (Value.inr x)) |>.bind _) = _
  simp only [Outcomes.ret_bind]
  rfl

private theorem inner_jump : (run.region env choice).returns 0 (0, .atom 8) 1 := by
  rw [choose_last]
  refine ⟨.block 0 .unit 0, .single ⟨by decide, ?_⟩, by decide, ?_⟩
  · exact ⟨.unit, 0, ⟨rfl, rfl⟩, .unit, 0, ⟨rfl, rfl⟩, rfl, rfl⟩
  · exact ⟨.atom 8, 1, ⟨.atom 17, 0, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩

private theorem captured : Trace.written yes noFault noDiv env capture
    (.finite id [row] (.ret 0 (.pair (.atom 8) (.atom 17)))) := by
  constructor
  · intro i e h
    cases i with
    | zero => cases Option.some.inj h; exact ⟨rfl, rfl⟩
    | succ i => simp [Trace.finite] at h
  · refine ⟨.block 0 (.atom 8) 1, .single ⟨by decide, inner_jump⟩, by decide, ?_⟩
    exact ⟨_, 1, ⟨_, 1, ⟨rfl, rfl⟩, _, 1, ⟨rfl, rfl⟩, rfl, rfl⟩, _, 1, ⟨rfl, rfl⟩, rfl, rfl⟩

example : Trace.binary yes noFault noDiv env capture.expand
    (.finite id [row] (.ret 0 (.pair (.atom 8) (.atom 17)))) :=
  (Trace.lower_iff _ _ _ _ _ _).mp captured

/-- The enclosing (empty) frame never completes a transfer. The
inner graph repeatedly invokes the same operation on its capture. -/
private def repeatCall : Region .mixed Bool :=
  .cfg (.cfg (.br 0 unit) 1 (fun _ => .br 0 (.op true (.var 1)))) 0 Fin.elim0

private def stream : Nat → Trace.Exchange Bool Nat := fun _ => row

private theorem offers_every (n : Nat) : Offers (Trace.replay (Trace.infinite stream)) env repeatCall
    0 true (.atom 17) n := by
  let o := runs (Trace.replay (Trace.infinite stream))
    (fun f x t _ => f = true ∧ x = .atom 17 ∧ t = n) noDiv
  let block := fun (_ : Fin 1) x => o.region (LambdaSSA.Semantics.extend env x)
    (Region.br 0 (.op true (.var 1)) : Region .mixed Bool)
  let next := Outcomes.next (o.region env (.br 0 unit)) block 0
  have reaches (m : Nat) : ∃ v, Flat.Infinite.Reach next (.block 0 v m) := by
    induction m with
    | zero => exact ⟨.unit, .single ⟨by decide, .unit, 0, ⟨rfl, rfl⟩, rfl, rfl⟩⟩
    | succ m ih =>
      obtain ⟨v, path⟩ := ih
      exact ⟨.atom 8, path.tail ⟨by decide, by decide, .atom 8, m + 1,
        ⟨.atom 17, m, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨v, path⟩ := reaches n
  exact ⟨.entry, .refl, .block 0 v n, path, by decide,
    .inl (.inr ⟨.atom 17, n, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)⟩

example : Trace.binary yes noFault noDiv env repeatCall.expand (.infinite id stream) :=
  (Trace.lower_iff _ _ _ _ _ _).mp
    ⟨fun _ _ h => by cases Option.some.inj h; exact ⟨rfl, rfl⟩, fun _ i _ => ⟨row, rfl, offers_every i⟩⟩

private def emptySwitch : Region .mixed Bool := .matchSum ix (.op true (.var 0)) Fin.elim0
private def fail (_ : Bool) (_ : Value Nat) (s t : Nat) := t = s + 5

/-- A primitive can fault even if a successful reply is also possible. -/
example : Trace.binary yes fail noDiv env emptySwitch.expand (.finite id [] (.call true (.atom 17) (.fault 5))) :=
  (Trace.lower_iff _ _ _ _ _ _).mp
    ⟨by simp [Trace.Admits, Trace.finite], .inl (.inr ⟨.atom 17, 0, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩), rfl⟩

/-- The same malformed switch gets stuck after a successful reply. -/
example : Trace.written yes fail noDiv env emptySwitch (.finite id [row] .stuck) := by
  refine ⟨captured.1, ?_, ?_⟩
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    exact ⟨row, rfl, .inl (.inr ⟨.atom 17, 0, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)⟩
  · simp [Trace.execute, Offers, emptySwitch, Operations.region, Operations.select, Operations.expr,
      runs, Outcomes.bind, Outcomes.ret, Outcomes.stuck]

open Boundary

example : ((Typed.indexed (α := Unit) (σ := Unit) Eq .mixed).obj sig).Sat off
    ((call true).equate (call false)) :=
  (Typed.sat_equate _ _ _ _ _).mpr same_outcomes

example (q : Profile) (e : Institution.RegionEquation q sig) :
    (Institution.regionEquations q sig).symm (Institution.regionEquations q sig e) = e :=
  (Institution.regionEquations q sig).symm_apply_apply e

example (q : Profile) (c : LambdaSSA.Region Bool) :
    canonical q Bool ((canonical q Bool).symm c) = c := (canonical q Bool).apply_symm_apply c

example (q : Profile) : Nonempty ((Linked.indexed (τ := Ty Unit) (ε := Bool) Unit Nat q).institution ≅
    (Linked.binary Unit Nat).institution) := ⟨Linked.iso Unit Nat q⟩

end Silmaril.SSA.IndexedLambdaSSA.Nested.Checks
