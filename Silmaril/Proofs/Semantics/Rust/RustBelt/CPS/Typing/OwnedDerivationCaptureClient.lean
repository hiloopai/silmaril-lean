module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CaptureClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.CaptureClient Lifetime

private abbrev selfSlot : Expr × Slot := (.var "self", .function scheme)
private abbrev finishSlot : Expr × Slot := (.var "finish", .function scheme)
private abbrev runSlot : Expr × Slot := (.var "run", .function scheme)
private abbrev flagSlot : Expr × Slot := (.var "flag", .whole (.initialized flagType))
private abbrev shadowed : Expr × Slot := (.var "flag", .whole (.uninit 2))
private abbrev calleeScope : List String := ["self", "calleeReturn", "flag", "finish", "return"]

private theorem single_local_live (call : Lft) :
    ∀ κ ∈ ([(call, [])] : LocalCtx).map Prod.fst, CallLifetime [(call, [])] κ := by
  intro κ mem
  have equal : κ = call := by simpa using mem
  subst κ
  exact .fromParents List.mem_cons_self (by simp)

private theorem take_flag (name : String) (frame : OwnedDerivation.Context) :
    ExtractInputs ((.var name, .whole (.initialized flagType)) :: frame)
      (argumentContext #v[name] (scheme.instantiate ()).slots) frame := by
  have inputs : argumentContext #v[name] (scheme.instantiate ()).slots =
      [(.var name, .whole (.initialized flagType))] := by
    simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
  rw [inputs]
  exact .cons (.perm (.refl _)) .nil

theorem finish_body_derived (call : Lft) :
    Body "calleeReturn" [(call, [])] ["calleeReturn", "input"]
      [(.var "input", .whole (.initialized flagType))] moveBoxFunctionBody [] [(call, [])] (.owned flagType) := by
  unfold moveBoxFunctionBody
  apply Body.new (n := 1) (by decide)
  apply Body.move (ty := .initialized flagType) (by decide) (by decide) (.refl _)
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private theorem base_derived (call : Lft) :
    Body "calleeReturn" [(call, [])] calleeScope [flagSlot, selfSlot, finishSlot] baseArm
      [] [(call, [])] (.owned flagType) := by
  unfold baseArm
  apply Body.letCall (rest := [selfSlot, finishSlot]) scheme () #v["flag"]
    (by decide) (by decide) (by decide) (by decide) (by simp [calleeScope])
    (by simp) (single_local_live call) (by simp [scheme, SignatureScheme.instantiate,
      Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · exact take_flag "flag" [selfSlot, finishSlot]
  · apply Body.forgetFunction (p := .var "self") (scheme := scheme) (.perm (.swap _ _ _))
    apply Body.forgetFunction (p := .var "finish") (scheme := scheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private theorem recursive_arm_derived (call : Lft) :
    Body "calleeReturn" [(call, [])] calleeScope [flagSlot, selfSlot, finishSlot] recursiveArm
      [] [(call, [])] (.owned flagType) := by
  unfold recursiveArm
  apply Body.delete (ty := .initialized flagType) (by decide) (.perm (.refl _))
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 0) (by decide) rfl (.refl _)
  apply Body.letCall (rest := [selfSlot, finishSlot]) scheme () #v["baseFlag"]
    (by decide) (by decide) (by decide) (by decide) (by simp [calleeScope])
    (by simp) (single_local_live call) (by simp [scheme, SignatureScheme.instantiate,
      Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · exact take_flag "baseFlag" [selfSlot, finishSlot]
  · apply Body.forgetFunction (p := .var "self") (scheme := scheme) (.perm (.swap _ _ _))
    apply Body.forgetFunction (p := .var "finish") (scheme := scheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private theorem callee_derived (call : Lft) :
    Body "calleeReturn" [(call, [])] calleeScope [selfSlot, flagSlot, finishSlot] recursiveBody
      [] [(call, [])] (.owned flagType) := by
  unfold recursiveBody
  apply Body.caseOwn (variants := variants) [(baseArm, .whole), (recursiveArm, .whole)]
    (.var (by decide)) rfl (.perm (.swap _ _ _)) rfl
  intro i payload e mode lookup arm
  cases i with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact base_derived call
  | succ i =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      exact recursive_arm_derived call
    | succ i => simp [variants] at lookup

theorem with_recursive_capture_derived {root : Lifetime.Lft} {tail : Expr}
    (derived : Body "return" [(root, [])] ["run", "flag", "finish", "return"]
      [(.var "run", .function scheme), (.var "flag", .whole (.uninit 2)), (.var "finish", .function scheme)] tail) :
    Body "return" [(root, [])] ["return"] [] (withRecursiveCapture tail) := by
  unfold withRecursiveCapture finishCode recursiveCode
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide)
  · intro _ call
    simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext,
      Signature.external, Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime] using finish_body_derived call
  apply Body.new (n := 2) (by decide)
  apply Body.letRecFunctionCapture (capture := "finish") #v["flag"] scheme scheme
    (by decide) (by decide) (by decide) (by decide) (by decide) (by simp)
  · intro _ call
    simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext,
      Signature.external, Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime,
      visibleScope, calleeScope, selfSlot, flagSlot, finishSlot] using callee_derived call
  exact derived

theorem capture_call_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply with_recursive_capture_derived
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := variants) (tag := 1) (by decide) rfl (.refl _)
  let saved : OwnedDerivation.Context := [runSlot, shadowed, finishSlot]
  apply Body.letCall (rest := saved) scheme () #v["start"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
    (single_local_live root) (by simp [scheme, SignatureScheme.instantiate,
      Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · exact take_flag "start" saved
  apply Body.letCall (rest := saved) scheme () #v["result"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp [saved])
    (single_local_live root) (by simp [scheme, SignatureScheme.instantiate,
      Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime]) (call_outlives_nil _ _)
  · exact take_flag "result" saved
  unfold cleanup
  apply Body.delete (ty := .initialized flagType) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 2) (by decide) (.perm (.swap _ _ _))
  apply Body.forgetFunction (p := .var "run") (scheme := scheme) (.perm (.refl _))
  apply Body.forgetFunction (p := .var "finish") (scheme := scheme) (.perm (.refl _))
  apply Body.new (n := 0) (by decide)
  exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CaptureClient
