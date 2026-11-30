module

public import Silmaril.Compiler.C.WordDiamond.Defs
public import Silmaril.Machine.SeaOfNodes.Diamond.RTL.MLIR.Thms

public section
namespace Silmaril.Compiler.C.WordDiamond.Proofs

open Silmaril.Machine.Lir (Memory Word ofBool)
open Silmaril.Machine.SeaOfNodes.Diamond
open Silmaril.SSA.RVSDG (Locals)
open Silmaril.SSA.SeaOfNodes.Diamond
open Silmaril.Isotope.LambdaSSA.Semantics

private theorem compare_wires (expr : Binary Comparison) (x y : Word)
    {past : List (List RTL.PortTy)} (locals : Locals (Val RTL.model.value) past) :
    (RTL.model.run expr.op.lower (expr.wires.read (RTL.entry x y) locals)).down =
      expr.eval Comparison.eval x y := by
  obtain ⟨op, left, right⟩ := expr
  cases op <;> cases left <;> cases right <;> rfl

private theorem arithmetic_wires (expr : Binary Arithmetic) (x y : Word)
    {past : List (List RTL.PortTy)} (locals : Locals (Val RTL.model.value) past) :
    RTL.model.run expr.op.lower (expr.wires.read (RTL.entry x y) locals) =
      expr.eval Arithmetic.eval x y := by
  obtain ⟨op, left, right⟩ := expr
  cases op <;> cases left <;> cases right <;> rfl

private theorem denote_diamond (body : Body) (x y : Word) :
    body.toDiamond.denote RTL.model (RTL.entry x y) =
      (if body.test.eval Comparison.eval x y then body.yes else body.no).eval Arithmetic.eval x y := by
  let locals := body.toDiamond.dataflow.eval RTL.model (RTL.entry x y) PUnit.unit
  have test : (read RTL.model body.toDiamond.predicate (RTL.entry x y) locals).down =
      body.test.eval Comparison.eval x y :=
    compare_wires body.test x y (past := []) PUnit.unit
  unfold Graph.denote
  change read RTL.model _ (RTL.entry x y) locals = _
  rw [test]
  cases body.test.eval Comparison.eval x y
  · exact arithmetic_wires body.no x y _
  · exact arithmetic_wires body.yes x y _

theorem run_eq_mlir {body : Body} {target : RTL.WordDiamond Producers}
    (related : body.LowersTo target) (x y : Word) {σ : Type} (initial : σ) :
    body.run x y initial =
      .ok (.returned (MLIR.denote RTL.model target (RTL.entry x y)), initial) := by
  change target = body.toDiamond at related
  subst target
  rw [MLIR.denote_eq, denote_diamond]
  unfold Body.run Body.toFlow Flow.Stmt.run Flow.Step.bind semantics Flow.Step.pure
  cases h : body.test.eval Comparison.eval x y <;> simp [h, ofBool, Flow.Stmt.run,
    Flow.Step.bind, Flow.Step.pure]

theorem rtl_returns_iff {body : Body} {target : RTL.WordDiamond Producers}
    (related : body.LowersTo target) (x y result : Word) (initial final : Memory) :
    (RTL.lower target).oracle 0 [x, y] initial [result] final ↔
      body.run x y initial = .ok (.returned result, final) := by
  rw [RTL.lower_returns_iff_mlir, run_eq_mlir related]
  constructor
  · rintro ⟨values, rfl⟩
    cases (List.cons.inj values).1
    rfl
  · intro runs
    obtain ⟨returned, state⟩ := Prod.mk.inj (Except.ok.inj runs)
    exact ⟨congrArg (fun value => [value]) (Flow.Control.returned.inj returned).symm, state.symm⟩

theorem lambdaSSA_eval_iff {body : Body} {target : RTL.WordDiamond Producers}
    (related : body.LowersTo target) (x y : Word) {σ : Type} (initial final : σ) (label : Nat)
    (payload : Silmaril.Isotope.Value (LambdaSSA.Atom RTL.model)) :
    Region.Eval (LambdaSSA.instruction RTL.model) (LambdaSSA.inputEnv RTL.model (RTL.entry x y))
        (LambdaSSA.lower target) initial label payload final ↔
      ∃ result, body.run x y initial = .ok (.returned result, final) ∧
        label = 0 ∧ payload = LambdaSSA.encode RTL.model (sort := RTL.word) result := by
  rw [RTL.lower_lambdaSSA_eval_iff_mlir, run_eq_mlir related]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩
  · rintro ⟨result, runs, labelEq, payloadEq⟩
    obtain ⟨returnedEq, rfl⟩ := Prod.mk.inj (Except.ok.inj runs)
    cases Flow.Control.returned.inj returnedEq
    exact ⟨labelEq, payloadEq, rfl⟩

end Silmaril.Compiler.C.WordDiamond.Proofs
