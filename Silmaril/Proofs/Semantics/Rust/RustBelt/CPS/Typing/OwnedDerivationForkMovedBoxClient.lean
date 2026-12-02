module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ForkMovedBoxClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaptureClient.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Thms
import Silmaril.Semantics.Rust.RustBelt.CPS.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.ForkMovedBoxClient
open Iris.ProgramLogic
open OwnedDerivation.CaptureClient (finishCode flagType variants scheme)

private abbrev runSlot : Expr × Slot := (.var "run", .function scheme)
private abbrev sentSlot : Expr × Slot := (.var "sent", .whole (.initialized flagType))
private abbrev frameSlot : Expr × Slot := (.var "flag", .whole (.uninit 2))

private theorem worker_derived :
    Body "childReturn" [] ["childReturn", "run", "sent"] [runSlot, sentSlot]
      (workerCall (.var "run") (.var "sent")) [] [] (.owned flagType) := by
  unfold workerCall
  apply Body.letCall (rest := [runSlot]) scheme () #v["sent"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
    (by simp) (by simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
      List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · have input : argumentContext #v["sent"] (scheme.instantiate ()).slots = [sentSlot] := by
      simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
    rw [input]
    exact .cons (.perm (.swap _ _ _)) .nil
  · apply Body.forgetFunction (p := .var "run") (scheme := scheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

theorem fork_moved_box_derived : MainDerivation "return" body := by
  intro root
  unfold body finishCode prepareBox forkThen
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide)
  · intro _ call
    simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext,
      Signature.external, Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime] using OwnedDerivation.CaptureClient.finish_body_derived call
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 0) (by decide) rfl (.refl _)
  have inputs : argumentContext #v["run", "sent"] #v[.function scheme, .whole (.initialized flagType)] =
      [runSlot, sentSlot] := by simp [argumentContext]
  apply Body.forkSend (rest := [frameSlot]) #v["run", "sent"]
    #v[.function scheme, .whole (.initialized flagType)] flagType (by decide) (by simp)
  · rw [inputs]
    intro entry mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact .function scheme
    · rcases List.mem_singleton.mp mem with rfl
      exact .box flagType
  · rw [inputs]
    exact .cons (.perm (List.perm_append_comm (l₁ := [sentSlot, frameSlot]) (l₂ := [runSlot])))
      (.cons (.perm (.refl _)) .nil)
  · rw [inputs]
    exact worker_derived
  · unfold OwnedDerivation.ForkClient.parent
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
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

private theorem allocate_let (name : String) (tail : Expr) (closed : tail.Closed [name])
    (size : Int) (positive : 0 < size) (heap : Heap) (loc : Operational.Location)
    (fresh : ∀ i, heap (loc.shift i) = none) :
    Reaches ([.letIn (.named name) (newExpr size) tail], heap)
      ([tail.subst name (.lit (.loc loc))], heap.initMem loc size) := by
  let resume : Value := .recursive .anon [.named name] tail closed
  let ctx : CPS.Context := [.appR resume [] []]
  let branches : List Expr := [.alloc (.lit (.int size)), .lit (.loc ⟨41, 1337⟩)]
  let test := Expr.binOp .le (.lit (.int size)) (.lit (.int 0))
  have beginAlloc : Language.ErasedStep ([ctx.fill (newExpr size)], heap)
      ([ctx.fill (.case test branches)], heap) := by
    apply single_step ctx
    exact .control (.beta (by
      intro arg member
      rcases List.mem_singleton.mp member with rfl
      rfl) rfl rfl)
  have testPositive : Language.ErasedStep ([ctx.fill (.case test branches)], heap)
      ([ctx.fill (.case (.lit (.int 0)) branches)], heap) := by
    apply single_step (.case branches :: ctx)
    simpa only [ite_eq_right (Int.not_le.mpr positive)] using HeadStep.binOp (BinOpEval.le (heap := heap) size 0)
  have choose : Language.ErasedStep ([ctx.fill (.case (.lit (.int 0)) branches)], heap)
      ([ctx.fill (.alloc (.lit (.int size)))], heap) :=
    single_step ctx (.control (.case (by decide) rfl))
  have alloc : Language.ErasedStep ([ctx.fill (.alloc (.lit (.int size)))], heap)
      ([ctx.fill (.lit (.loc loc))], heap.initMem loc size) :=
    single_step ctx (.alloc positive fresh)
  have bind : Language.ErasedStep ([ctx.fill (.lit (.loc loc))], heap.initMem loc size)
      ([tail.subst name (.lit (.loc loc))], heap.initMem loc size) :=
    single_step [] (beta_one .anon (.named name) tail closed (.lit (.loc loc)) (heap.initMem loc size))
  exact (((((.single beginAlloc : Reaches _ _)).tail testPositive).tail choose).tail alloc).tail bind

theorem fork_moved_box_reaches (frame sent : Operational.Location) (separate : sent.block ≠ frame.block) :
    Reaches ([entry (mainValue fork_moved_box_derived)], Heap.empty)
      ([.letIn .anon (.lit .poison) (ForkClient.parentAt frame), movedWorker sent],
        ((Heap.empty.initMem frame 2).initMem sent 1).set sent ⟨.rst 0, .lit (.int 0)⟩) := by
  let heapFrame := Heap.empty.initMem frame 2
  let heapBoth := heapFrame.initMem sent 1
  let locked := heapBoth.set sent ⟨.wst, .lit .poison⟩
  let initialized := heapBoth.set sent ⟨.rst 0, .lit (.int 0)⟩
  let afterFrame := prepareBox finishCode (OwnedDerivation.ForkClient.parent.subst "return" exitCont.toExpr)
  let afterBox := Expr.letIn .anon (sumUnitExpr 0 (.var "sent"))
    (forkThen finishCode (.var "sent") (OwnedDerivation.ForkClient.parentAt frame))
  let parent := OwnedDerivation.ForkClient.parentAt frame
  let ready := forkThen finishCode (.lit (.loc sent)) parent
  let entered := body.subst "return" exitCont.toExpr
  have enter : Reaches ([entry (mainValue fork_moved_box_derived)], Heap.empty) ([entered], Heap.empty) := by
    rw [entry, main_value_to_expr]
    exact .single (single_step [] (beta_one .anon (.named "return") body rfl exitCont Heap.empty))
  have bindRun : Language.ErasedStep ([entered], Heap.empty)
      ([.letIn (.named "flag") (newExpr 2) afterFrame], Heap.empty) := by
    let fn : Value := .recursive .anon [.named "calleeReturn", .named "input"] moveBoxFunctionBody rfl
    let tail := Expr.letIn (.named "flag") (newExpr 2)
      (prepareBox (.var "run") (OwnedDerivation.ForkClient.parent.subst "return" exitCont.toExpr))
    exact single_step [] (beta_one .anon (.named "run") tail rfl fn Heap.empty)
  have frameStep : Reaches ([.letIn (.named "flag") (newExpr 2) afterFrame], Heap.empty)
      ([.letIn (.named "sent") (newExpr 1) afterBox], heapFrame) :=
    allocate_let "flag" afterFrame rfl 2 (by decide) Heap.empty frame (fun _ => rfl)
  have boxStep : Reaches ([.letIn (.named "sent") (newExpr 1) afterBox], heapFrame)
      ([.letIn .anon (sumUnitExpr 0 (.lit (.loc sent))) ready], heapBoth) := by
    apply allocate_let "sent" afterBox rfl 1 (by decide) heapFrame sent
    intro i
    simp [heapFrame, Heap.empty, Heap.initMem, Operational.InRange, Operational.Location.shift, separate]
  let resume : Value := .recursive .anon [.anon] ready rfl
  let store : CPS.Context := [.appR resume [] []]
  have beginWrite : Language.ErasedStep ([store.fill (sumUnitExpr 0 (.lit (.loc sent)))], heapBoth)
      ([store.fill (.write .na2 (.lit (.loc sent)) (.lit (.int 0)))], locked) :=
    single_step store (.writeNa1 rfl (by simp [heapBoth, Heap.initMem, Operational.InRange]))
  have commitWrite : Language.ErasedStep
      ([store.fill (.write .na2 (.lit (.loc sent)) (.lit (.int 0)))], locked)
      ([store.fill (.lit .poison)], initialized) := by
    have step := HeadStep.writeNa2 (l := sent) (e := .lit (.int 0)) (v := .lit (.int 0))
      (old := .lit .poison) (heap := locked) rfl (by simp [locked, Heap.set])
    have after : locked.set sent ⟨.rst 0, .lit (.int 0)⟩ = initialized := by
      funext p
      by_cases eq : p = sent <;> simp [locked, initialized, Heap.set, eq]
    rw [after] at step
    exact single_step store step
  have resumeStep : Language.ErasedStep ([store.fill (.lit .poison)], initialized) ([ready], initialized) :=
    single_step [] (beta_one .anon .anon ready rfl (.lit .poison) initialized)
  have forkStep : Language.ErasedStep ([ready], initialized)
      ([.letIn .anon (.lit .poison) parent, movedWorker sent], initialized) :=
    single_step [.appR (.recursive .anon [.anon] parent rfl) [] []] .fork
  exact (((((enter.tail bindRun).trans frameStep).trans boxStep).tail beginWrite).tail commitWrite
    |>.tail resumeStep).tail forkStep

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ForkMovedBoxClient
