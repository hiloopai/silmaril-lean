module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.FunctionInstructionClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.FunctionInstructionClient Lifetime Iris.ProgramLogic

private theorem yield_derived {call : Lft} {scope : List String} {number : String}
    (fresh : "result" ∉ scope) (bound : number ∈ scope) (ret : "calleeReturn" ∈ scope) :
    Body "calleeReturn" [(call, [])] scope [(.var number, .value .integer)] (yieldInteger number)
      [] [(call, [])] (.owned .integer) [] := by
  unfold yieldInteger
  apply Body.new (n := 1) fresh
  apply Body.assign (.layout .integer rfl) (.var List.mem_cons_self)
    (.var (List.mem_cons_of_mem _ bound)) (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  exact .returnBox (List.mem_cons_of_mem _ ret) List.mem_cons_self (.perm (.refl _))

private theorem code_derived (κ : Lft) :
    Body "calleeReturn" [(κ, [])] ["self", "calleeReturn", "number", "flag", "return"]
      ((.var "self", .function scheme) :: captures) code [] [(κ, [])] (.owned .integer) [] := by
  unfold code
  apply Body.forgetFunction (p := .var "self") (scheme := scheme) (.perm (.refl _))
  apply Body.ifBool (.var (by decide)) (List.mem_cons_of_mem _ List.mem_cons_self)
  · apply Body.releaseValue (p := .var "flag") (ty := .boolean) (.perm (.swap _ _ _))
    exact yield_derived (number := "number") (by decide) (by decide) (by decide)
  · apply Body.releaseValue (p := .var "flag") (ty := .boolean) (.perm (.swap _ _ _))
    apply Body.releaseValue (p := .var "number") (ty := .integer) (.perm (.refl _))
    apply Body.intLiteral 0 (by decide)
    exact yield_derived (number := "zero") (by decide) (by decide) (by decide)

theorem instruction (root : Lft) :
    Instruction ["number", "flag", "return"] [(root, [])] []
      captures function.expr ⟨[], some (.function scheme)⟩ := by
  apply Instruction.function function (by decide) (by decide) (by decide)
  · constructor
    · intro entry member
      simp [captures] at member
      rcases member with rfl | rfl <;> exact .var (by decide)
    · intro entry member
      simp [captures] at member
      rcases member with rfl | rfl <;> exact .value _
    · intro entry member
      simp [captures] at member
      rcases member with rfl | rfl <;> exact .value _
  · intro _ κ
    simpa [function, FunctionIntro.bodyScope, FunctionIntro.bodyContext, FunctionIntro.binders, visibleScope,
      scheme, SignatureScheme.instantiate, Signature.slots, Signature.external, SignatureArgument.lifetime,
      argumentContext] using code_derived κ

private theorem worker_derived :
    Body "childReturn" [] ["childReturn", "run"] [(.var "run", .function scheme)] worker [] [] (.owned .integer) := by
  unfold worker
  apply Body.call (resultName := "returned") (rest := [(.var "run", .function scheme)]) scheme () #v[]
    (.var (by decide)) (by simp) (by decide) (by decide) (by decide) List.mem_cons_self
    (by simp) (by simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.lifetime, CallBorrowLifetimes])
    (call_outlives_nil _ _) (by
      simp [pathArgumentContext, scheme, SignatureScheme.instantiate, Signature.slots]
      exact .nil) .outer
  exact .trans (.perm (.swap _ _ _)) (.frame [_] (.drop _))

theorem derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.boolLiteral true (by decide)
  apply Body.intLiteral 37 (by decide)
  apply Body.letInstruction (instruction root) (by decide)
    (.cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil))
  apply Body.forkFunction scheme .integer (by decide) (by decide) (.perm (.refl _)) worker_derived
  unfold parent
  apply Body.new (n := 0) (by decide)
  exact .jump (by decide) (by decide) (.inr rfl) (.refl _)

private theorem step (before : List Expr) (ctx : CPS.Context) {e out : Expr} {children : List Expr}
    (head : HeadStep e Heap.empty out Heap.empty children) :
    Language.ErasedStep (before ++ [ctx.fill e], Heap.empty) (before ++ [ctx.fill out] ++ children, Heap.empty) :=
  ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill ctx head⟩) before []⟩

private theorem beta (self arg : Binder) (e : Expr) (closed : e.Closed (Binder.names [self, arg])) (v : Value) :
    HeadStep (.app (Value.recursive self [arg] e closed).toExpr [v.toExpr])
      Heap.empty (unaryBody self arg e v) Heap.empty [] :=
  .control (.beta (by simp [toValue_toExpr]) closed rfl)

theorem child_uses_captures :
    Reaches ([entry (mainValue derived)], Heap.empty) ([afterFork, capturedBranch], Heap.empty) := by
  let parentCode := parent.subst "return" exitCont.toExpr
  let forkBody := forkChild "childReturn" 1 worker
  let forkTail := Expr.letIn .anon (.fork forkBody) parentCode
  let child := forkBody.subst "run" closedFunction.toExpr
  let flag := Typing.boolLiteral true
  let number : Value := .lit (.int 37)
  let bindFn := Expr.letIn (.named "run") function.expr forkTail
  let bindNumber := Expr.letIn (.named "number") number.toExpr bindFn
  let bindFlag := Expr.letIn (.named "flag") flag.toExpr bindNumber
  have enter : Language.ErasedStep ([entry (mainValue derived)], Heap.empty) ([bindFlag], Heap.empty) := by
    rw [entry, main_value_to_expr]
    exact step [] [] (beta .anon (.named "return") body rfl exitCont)
  have captureFlag : Language.ErasedStep ([bindFlag], Heap.empty)
      ([bindNumber.subst "flag" flag.toExpr], Heap.empty) :=
    step [] [] (beta .anon (.named "flag") bindNumber rfl flag)
  have captureNumber : Language.ErasedStep ([bindNumber.subst "flag" flag.toExpr], Heap.empty)
      ([Expr.letIn (.named "run") closedFunction.toExpr forkTail], Heap.empty) :=
    step [] [] (beta .anon (.named "number") (bindFn.subst "flag" flag.toExpr) rfl number)
  have install : Language.ErasedStep ([Expr.letIn (.named "run") closedFunction.toExpr forkTail], Heap.empty)
      ([.letIn .anon (.fork child) parentCode], Heap.empty) :=
    step [] [] (beta .anon (.named "run") forkTail rfl closedFunction)
  have spawn : Language.ErasedStep ([.letIn .anon (.fork child) parentCode], Heap.empty)
      ([afterFork, child], Heap.empty) :=
    step [] [.appR (.recursive .anon [.anon] parentCode rfl) [] []] .fork
  have enterChild : Language.ErasedStep ([afterFork, child], Heap.empty)
      ([afterFork, callPaths closedFunction.toExpr [] childExit], Heap.empty) :=
    step [afterFork] [] (beta .anon (.named "childReturn")
      (worker.subst "run" closedFunction.toExpr) rfl childExit)
  let invoked := unaryBody (.named "self") (.named "calleeReturn") capturedCode (endCallCont childExit)
  have enterCall : Language.ErasedStep ([afterFork, callPaths closedFunction.toExpr [] childExit], Heap.empty)
      ([afterFork, invoked], Heap.empty) :=
    step [afterFork] [] (beta (.named "self") (.named "calleeReturn") capturedCode rfl (endCallCont childExit))
  have choose : Language.ErasedStep ([afterFork, invoked], Heap.empty) ([afterFork, capturedBranch], Heap.empty) :=
    step [afterFork] [] (.control (.case (by decide) rfl))
  have captured := ((FromMathlib.Relation.ReflTransGen.single enter).tail captureFlag).tail captureNumber
  have forked := (captured.tail install).tail spawn
  exact ((forked.tail enterChild).tail enterCall).tail choose

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.FunctionInstructionClient
