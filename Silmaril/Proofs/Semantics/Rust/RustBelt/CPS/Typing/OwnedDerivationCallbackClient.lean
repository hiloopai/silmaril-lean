module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallbackClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.CallbackClient Lifetime

private theorem callback_derived (selected : Vector Lft 2) (call : Lft) :
    let signature := callbackScheme.instantiate selected
    Body "calleeReturn" [(call, [])] ["calleeReturn", "input"]
      (argumentContext #v["input"] signature.slots) returnedBorrowFunctionBody
      [] [(call, [])] signature.result (signature.external call) := by
  simp [callbackScheme, callback, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
    SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve, Signature.slots,
    SignatureArgument.contents, argumentContext]
  unfold returnedBorrowFunctionBody
  apply Body.unpackUnique (κ := selected[0]) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  apply Body.new (n := 1) (by decide)
  apply Body.packUnique (κ := selected[0]) (ty := tagged) (by decide) (by decide) (.refl _)
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private abbrev received : Expr × Slot := (.var "received", .function callbackScheme)

private theorem invoke_derived (call : Lft) :
    Body "invokeReturn" [(call, [])] ["invokeReturn", "callbackBox"]
      [(.var "callbackBox", .whole (.callback callback))] invokeBody := by
  unfold invokeBody
  apply Body.unpackValue (.callback callback) (by decide) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.newLifetime [call]
  intro child
  let L : LocalCtx := [(child, [call]), (call, [])]
  have callLive : CallLifetime L call :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have childLive : CallLifetime L child :=
    .fromParents List.mem_cons_self (by simpa using callLive)
  apply Body.new (n := 1) (by decide)
  let blocked : Expr × Slot := (.var "owner", .blockedBox child tagged)
  apply Body.borrowBox (κ := child) (ty := tagged) (.var (by decide)) (.perm (.swap _ _ _))
  apply Body.packUnique (κ := child) (ty := tagged) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  apply Body.letCall (rest := [blocked, received]) callbackScheme #v[child, call] #v["arg"]
    (by decide) (by decide) (by decide) (by decide) (by simp)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro k found
    have same : k = child ∨ k = call := by simpa using found
    rcases same with rfl | rfl
    · exact childLive
    · exact callLive
  · simp [callbackScheme, callback, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
      SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
      Signature.borrowLifetimes, SignatureArgument.lifetime]
  · intro edge member
    have same : edge = (child, call) := by
      simpa [callbackScheme, callback, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
        SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve] using member
    cases same
    exact .localParent (parents := [call]) List.mem_cons_self List.mem_cons_self
  · have inputs : argumentContext #v["arg"] (callbackScheme.instantiate #v[child, call]).slots =
        [(.var "arg", .whole (.unique child tagged))] := by
      simp [callbackScheme, callback, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
        SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve, Signature.slots,
        SignatureArgument.contents, argumentContext]
    rw [inputs]
    have take : ExtractInputs [(.var "arg", .whole (.unique child tagged)), blocked, received]
        [(.var "arg", .whole (.unique child tagged))] [blocked, received] :=
      .cons (.perm (.refl _)) .nil
    exact take
  · unfold useInstantiatedResult
    apply Body.unpackUnique (κ := child) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := child) (variants := [.unit]) [cleanup]
      (.var (by decide)) childLive (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := child) (.perm (.refl _))
      unfold cleanup
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, blocked, received]
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "received") (scheme := callbackScheme) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp at lookup

theorem callback_call_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.letFunction #v["input"] callbackScheme (by decide) (by decide) (by decide)
  · exact callback_derived
  apply Body.letFunction #v["callbackBox"] invokeScheme (by decide) (by decide) (by decide)
  · intro _ call
    simpa [invokeScheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents,
      argumentContext, Signature.external, Signature.borrowLifetimes, List.filterMap, SignatureArgument.lifetime]
      using invoke_derived call
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.callback callback) (by decide) (by decide) (List.Perm.cons _ (.swap _ _ _))
  let known : Expr × Slot := (.var "invoke", .function invokeScheme)
  apply Body.letCall (rest := [known]) invokeScheme () #v["inputBox"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
  · intro k member
    have same : k = root := by simpa using member
    subst k
    exact .fromParents List.mem_cons_self (by simp)
  · simp [invokeScheme, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.lifetime]
  · exact call_outlives_nil _ _
  · have inputs : argumentContext #v["inputBox"] (invokeScheme.instantiate ()).slots =
        [(.var "inputBox", .whole (.callback callback))] := by
      simp [invokeScheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
    rw [inputs]
    have take : ExtractInputs [(.var "inputBox", .whole (.callback callback)), known]
        [(.var "inputBox", .whole (.callback callback))] [known] :=
      .cons (.perm (.refl _)) .nil
    exact take
  · apply Body.forgetFunction (p := .var "invoke") (scheme := invokeScheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.CallbackClient
