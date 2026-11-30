module

public import Silmaril.Compiler.C.Compact.LayoutScalar.Defs
public import Silmaril.Compiler.C.Compact.Layout.Thms
public import Silmaril.Compiler.C.Compact.Scalar.Thms

public section
namespace Silmaril.Proofs.Compiler.C.CompactLayoutScalar

open Silmaril.Compiler.C Silmaril.Compiler.C.Compact Silmaril.Compiler.C.Compact.LayoutScalar

theorem signedIntRange {n : Int} (fits : Layout.SignedType.sint.fits n = true) :
    Scalar.IntType.int.inRange n = true := by
  change decide (-2147483648 ≤ n ∧ n ≤ 2147483647) = true at fits
  change decide (-2147483648 ≤ n ∧ n < 2147483648) = true
  obtain ⟨lower, upper⟩ := of_decide_eq_true fits
  exact decide_eq_true ⟨lower, by omega⟩

theorem memberEntry {view : Layout.Projection} {base : Nat} {n : Int}
    {src : Layout.State} {dst : ProjectedState} (related : EntryRel view base n src dst) :
    Layout.locateMember src view.ref view.field = .ok (⟨view.ref, view.field, view.member⟩, some n) ∧
    (base + view.member.offset) % view.member.ty.width = 0 ∧
    base + view.member.offset + view.member.ty.width ≤ base + view.ref.shape.size := by
  obtain ⟨cells, live, found, cell, _⟩ := related.projection
  exact ⟨(Layout.locateMember_at live found).trans (by rw [cell, related.initialized]),
    Layout.memberAddress found related.aligned⟩

theorem read_agrees (view : Layout.Projection) (base : Nat) (n : Int) :
    Flow.Step.Agrees (EntryRel view base n) Eq (FieldReadRel n) (readLayout view) (readProjected view) := by
  intro src dst related
  have agreement := (Layout.projection_agrees view).eval
    (Layout.Projection.ExprRel.read (view := view)) related.projection
  have projected : view.semantics.eval .read dst.field = .ok (.signed .sint n, dst.field) := by
    simp [Layout.Projection.semantics, related.signedInt, related.initialized, Layout.readSigned,
      related.fits, Except.map]
  rw [projected] at agreement
  cases actual : Layout.semantics.eval (.member view.ref view.field) src with
  | error stop => simp [actual, Flow.ResultRel] at agreement
  | ok pair =>
    obtain ⟨value, updated⟩ := pair
    rw [actual] at agreement
    obtain ⟨rfl, _⟩ := agreement
    have unchanged := Layout.eval_readonly actual
    subst updated
    simpa [readLayout, readProjected, actual, projected, Except.mapError, Except.map, Flow.ResultRel,
      FieldReadRel] using related

private theorem scalarReader (n : Int) : (scalarEntry n).read = scalarRead n := by
  funext index
  simp only [scalarEntry, Scalar.State.read, Array.getElem?_singleton, scalarRead]
  split <;> rfl

private theorem admitDepth {code : Scalar.ErasedExpr} {target : Scalar.IntType}
    {expr : Scalar.Expr [.int] target} (checked : code.admit [.int] target = .ok expr) :
    expr.erase.depth ≤ Scalar.expressionLimit := by
  rw [(Scalar.admit_sound checked).1]
  by_cases h : code.depth ≤ Scalar.expressionLimit
  · exact h
  · simp [Scalar.ErasedExpr.admit, h] at checked

theorem resume_agrees (view : Layout.Projection) (base : Nat) (n : Int)
    (target : Scalar.IntType) (code : Scalar.ErasedExpr) {lhs rhs : Layout.Value}
    (same : FieldReadRel n lhs rhs) :
    Flow.Step.Agrees (EntryRel view base n) Eq Eq (resume target code lhs)
      (resumeProjected target code rhs) := by
  obtain ⟨rfl, rfl⟩ := same
  intro src dst related
  cases checked : code.admit [.int] target with
  | error stop =>
    simp [resume, resumeProjected, checked, Flow.ResultRel]
  | ok expr =>
    have scalarEval := Scalar.Expr.eval_flow (scalarEntry n) expr (show 1 ≤ Scalar.slotLimit by decide) (admitDepth checked)
    change Scalar.semantics.eval expr.erase (scalarEntry n) =
      (expr.eval (Scalar.Env.ofRead (scalarEntry n).read)).map
        (fun result => (⟨target, result⟩, scalarEntry n)) at scalarEval
    rw [scalarReader] at scalarEval
    cases result : expr.eval (Scalar.Env.ofRead (scalarRead n)) with
    | error stop =>
      simp [resume, resumeProjected, checked, related.localEntry, scalarEval, result, Except.mapError, Except.map,
        Flow.ResultRel]
    | ok value =>
      have unchanged : { dst with locals := scalarEntry n } = dst := by
        cases dst with
        | mk field locals =>
          have same := related.localEntry
          change locals = scalarEntry n at same
          cases same
          rfl
      simp [resume, resumeProjected, checked, related.localEntry, scalarEval, result,
        Except.mapError, Except.map, Flow.ResultRel, unchanged, related]

private theorem resume_readonly {target : Scalar.IntType} {code : Scalar.ErasedExpr}
    {input : Layout.Value} {src updated : Layout.State} {result : Scalar.Value}
    (ran : resume target code input src = .ok (result, updated)) : updated = src := by
  cases input with
  | signed ty n =>
    cases ty with
    | schar => simp [resume] at ran
    | sint =>
      cases admitted : code.admit [.int] target with
      | error stop => simp [resume, admitted] at ran
      | ok expr =>
        cases evaluated : expr.eval (Scalar.Env.ofRead (scalarRead n)) <;>
          simp [resume, admitted, evaluated, Except.mapError, Except.map] at ran
        exact ran.2.symm
  | size bytes => simp [resume] at ran
  | pointer ptr => simp [resume] at ran

theorem run_readonly {view : Layout.Projection} {target : Scalar.IntType} {code : Scalar.ErasedExpr}
    {src updated : Layout.State} {result : Scalar.Value}
    (ran : run view target code src = .ok (result, updated)) : updated = src := by
  cases loaded : Layout.semantics.eval (.member view.ref view.field) src with
  | error stop => simp [run, readLayout, Flow.Step.bind, loaded, Except.mapError] at ran
  | ok pair =>
    obtain ⟨input, middle⟩ := pair
    have resumed : resume target code input middle = .ok (result, updated) := by
      simpa [run, readLayout, Flow.Step.bind, loaded, Except.mapError] using ran
    exact (resume_readonly resumed).trans (Layout.eval_readonly loaded)

theorem run_agrees (view : Layout.Projection) (base : Nat) (n : Int)
    (target : Scalar.IntType) (code : Scalar.ErasedExpr) :
    Flow.Step.Agrees (EntryRel view base n) Eq Eq (run view target code)
      (runProjected view target code) :=
  Flow.Step.Agrees.bind (read_agrees view base n) (fun ⦃lhs rhs⦄ same =>
    resume_agrees view base n target code (lhs := lhs) (rhs := rhs) same)

end Silmaril.Proofs.Compiler.C.CompactLayoutScalar
