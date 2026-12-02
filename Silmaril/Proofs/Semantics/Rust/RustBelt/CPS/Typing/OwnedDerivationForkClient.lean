module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ForkClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaptureClient.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.ForkClient
open Iris.ProgramLogic
open OwnedDerivation.CaptureClient (flagType variants scheme with_recursive_capture_derived)

private abbrev runSlot : Expr × Slot := (.var "run", .function scheme)

private theorem worker_derived :
    Body "childReturn" [] ["childReturn", "run"] [runSlot] worker [] [] (.owned flagType) := by
  unfold worker
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 1) (by decide) rfl (.refl _)
  apply Body.letCall (rest := [runSlot]) scheme () #v["start"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
    (by simp) (by simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
      List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · have inputs : argumentContext #v["start"] (scheme.instantiate ()).slots =
        [(.var "start", .whole (.initialized flagType))] := by
      simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
    rw [inputs]
    exact .cons (.perm (.refl _)) .nil
  · apply Body.forgetFunction (p := .var "run") (scheme := scheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

theorem fork_capture_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply with_recursive_capture_derived
  apply Body.forkFunction scheme flagType (by decide) (by decide) (.perm (.refl _)) worker_derived
  unfold parent
  apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
  apply Body.forgetFunction (p := .var "finish") (scheme := scheme) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

private theorem single_step (ctx : CPS.Context) {e out : Expr} {heap next : Heap} {children : List Expr}
    (step : HeadStep e heap out next children) :
    Language.ErasedStep ([ctx.fill e], heap) (ctx.fill out :: children, next) :=
  ⟨[], .atomic (iris_primStep_iff.mpr ⟨rfl, .fill ctx step⟩) [] []⟩

private theorem beta_one (self arg : Binder) (code : Expr)
    (closed : code.Closed (Binder.names [self, arg])) (v : Value) (heap : Heap) :
    HeadStep (.app (Value.recursive self [arg] code closed).toExpr [v.toExpr])
      heap (unaryBody self arg code v) heap [] :=
  .control (.beta (by simp [toValue_toExpr]) closed rfl)

theorem fork_capture_reaches (l : Operational.Location) :
    Reaches ([entry (mainValue fork_capture_derived)], Heap.empty)
      ([.letIn .anon (.lit .poison) (parentAt l), spawnedWorker], Heap.empty.initMem l 2) := by
  let openWorker := forkChild "childReturn" flagType.width worker
  let afterReturn : Expr := .letIn .anon (.fork openWorker) (parent.subst "return" exitCont.toExpr)
  let makeRun : Expr := .letIn (.named "run") sentFunction.toExpr afterReturn
  let resume : Value := .recursive .anon [.named "flag"] makeRun rfl
  let allocation : CPS.Context := [.appR resume [] []]
  let arms : List Expr := [.alloc (.lit (.int 2)), .lit (.loc ⟨41, 1337⟩)]
  let box : Value := .lit (.loc l)
  let heap := Heap.empty.initMem l 2
  let forkTail : Expr := .letIn .anon (.fork openWorker) (parentAt l)
  let ready : Expr := .letIn .anon (.fork spawnedWorker) (parentAt l)
  let entered := body.subst "return" exitCont.toExpr
  have enter : Reaches ([entry (mainValue fork_capture_derived)], Heap.empty) ([entered], Heap.empty) := by
    rw [entry, main_value_to_expr]
    exact .single (single_step [] (beta_one .anon (.named "return") body rfl exitCont Heap.empty))
  have bindFinish : Language.ErasedStep ([entered], Heap.empty)
      ([allocation.fill (newExpr 2)], Heap.empty) := by
    let finish : Value := .recursive .anon [.named "calleeReturn", .named "input"]
      OwnedDerivation.moveBoxFunctionBody rfl
    exact single_step [] (beta_one .anon (.named "finish")
      (.letIn (.named "flag") (newExpr 2)
        (.letIn (.named "run") (OwnedDerivation.CaptureClient.recursiveCode.subst "return" exitCont.toExpr) afterReturn))
      rfl finish Heap.empty)
  have start : Language.ErasedStep ([allocation.fill (newExpr 2)], Heap.empty)
      ([allocation.fill (.case (.binOp .le (.lit (.int 2)) (.lit (.int 0))) arms)], Heap.empty) := by
    apply single_step allocation
    exact .control (.beta (by decide) rfl rfl)
  have positive : Language.ErasedStep
      ([allocation.fill (.case (.binOp .le (.lit (.int 2)) (.lit (.int 0))) arms)], Heap.empty)
      ([allocation.fill (.case (.lit (.int 0)) arms)], Heap.empty) :=
    single_step (.case arms :: allocation) (.binOp (.le 2 0))
  have choose : Language.ErasedStep ([allocation.fill (.case (.lit (.int 0)) arms)], Heap.empty)
      ([allocation.fill (.alloc (.lit (.int 2)))], Heap.empty) :=
    single_step allocation (.control (.case (by decide) rfl))
  have alloc : Language.ErasedStep ([allocation.fill (.alloc (.lit (.int 2)))], Heap.empty)
      ([allocation.fill box.toExpr], heap) :=
    single_step allocation (.alloc (by decide) (fun _ => rfl))
  have bindFlag : Language.ErasedStep ([allocation.fill box.toExpr], heap)
      ([.letIn (.named "run") sentFunction.toExpr forkTail], heap) :=
    single_step [] (beta_one .anon (.named "flag") makeRun rfl box heap)
  have bindRun : Language.ErasedStep ([.letIn (.named "run") sentFunction.toExpr forkTail], heap)
      ([ready], heap) := by
    have fixed := subst_eq_self_of_closed (parentAt l) "run" sentFunction.toExpr (scope := []) rfl (by simp)
    have code : unaryBody .anon (.named "run") forkTail sentFunction = ready := by
      change Expr.letIn .anon (.fork spawnedWorker) ((parentAt l).subst "run" sentFunction.toExpr) = _
      rw [fixed]
    rw [← code]
    exact single_step [] (beta_one .anon (.named "run") forkTail rfl sentFunction heap)
  have fork : Language.ErasedStep ([ready], heap)
      ([.letIn .anon (.lit .poison) (parentAt l), spawnedWorker], heap) :=
    single_step [.appR (.recursive .anon [.anon] (parentAt l) rfl) [] []] .fork
  exact (((((((enter.tail bindFinish).tail start).tail positive).tail choose).tail alloc).tail bindFlag).tail bindRun).tail fork

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkClient
