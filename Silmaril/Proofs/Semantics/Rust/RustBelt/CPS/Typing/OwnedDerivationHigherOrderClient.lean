module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.HigherOrderClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.HigherOrderClient Lifetime

private theorem adapt_input (L : LocalCtx) (E : ExternalCtx) :
    ArgumentSubtype L E (.callback supplied) (.callback throughRelay) := by
  apply ArgumentSubtype.callback (source := supplied) (target := throughRelay) rfl
  change FunctionSubtype L E suppliedScheme throughRelayScheme
  apply FunctionSubtype.variance (.indexed #v[.bound 0, .bound 0])
  · intro selected call
    change Vector Lft 1 at selected
    suffices check : CallOutlives L E [(selected[0], selected[0])] by
      simpa [suppliedScheme, throughRelayScheme, returnedScheme, supplied, throughRelay, returned,
        CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector, SignatureSelection.select,
        SignatureScheme.instantiate,
        Signature.external, SignatureArgument.mapLifetime, LifetimeRef.resolve, SignatureArgument.lifetime] using check
    intro edge mem
    rcases List.mem_singleton.mp mem with rfl
    exact .refl _
  · intro selected call
    have step : ArgumentSubtypes L E [.owned .integer] [.owned wide] :=
      .cons (.data rfl rfl (.layout (.packUnit .integer))) .nil
    simpa [suppliedScheme, throughRelayScheme, returnedScheme, supplied, throughRelay, returned,
        CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector, SignatureSelection.select,
        SignatureScheme.instantiate,
      Signature.external, SignatureArgument.mapLifetime, LifetimeRef.resolve, SignatureArgument.lifetime] using step
  · intro selected call
    exact .refl _

private theorem adapt_result (L : LocalCtx) (E : ExternalCtx) :
    ArgumentSubtype L E (.callback throughRelay) (.callback returned) := by
  apply ArgumentSubtype.callback (source := throughRelay) (target := returned) rfl
  change FunctionSubtype L E throughRelayScheme returnedScheme
  apply FunctionSubtype.variance (.fromFixed #v[static])
  · intro selected call
    simpa [suppliedScheme, throughRelayScheme, returnedScheme, supplied, throughRelay, returned,
        CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector, SignatureSelection.select,
        SignatureScheme.instantiate,
      Signature.external, SignatureArgument.mapLifetime, SignatureArgument.lifetime] using call_outlives_nil L E
  · intro selected call
    have step : ArgumentSubtypes L E [.owned .integer] [.owned .integer] :=
      .cons (.refl _) .nil
    simpa [suppliedScheme, throughRelayScheme, returnedScheme, supplied, throughRelay, returned,
        CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector, SignatureSelection.select,
        SignatureScheme.instantiate,
      Signature.external, SignatureArgument.mapLifetime, SignatureArgument.lifetime] using step
  · intro selected call
    exact .data (source := .owned wide) (target := .owned .integer) rfl rfl
      (.layout (.unpackUnit .integer))

theorem relay_subtype (L : LocalCtx) : FunctionSubtype L [] relaySource relayTarget := by
  apply FunctionSubtype.variance (.fixed relayTarget)
  · intro selected call
    exact call_outlives_nil _ _
  · intro selected call
    exact .cons (adapt_input L _) .nil
  · intro selected call
    exact adapt_result L _

theorem derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.letFunction #v["input"] suppliedScheme (by decide) (by decide) (by decide)
  · intro selected call
    simp [suppliedScheme, supplied, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
      SignatureScheme.instantiate, SignatureArgument.mapLifetime, Signature.slots, SignatureArgument.contents,
      argumentContext]
    unfold suppliedBody
    apply Body.new (n := 1) (by decide)
    apply Body.move (ty := .initialized wide) (dst := "moved") (src := "input")
      (by decide) (by decide) (.refl _)
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    exact .returnBox (by decide) (by decide) (.perm (.refl _))
  apply Body.letFunction #v["input"] relaySource (by decide) (by decide) (by decide)
  · intro selected call
    unfold relayBody
    apply Body.returnBox (by decide) (by decide)
    apply Extract.perm (hasty := rfl)
    simp [relaySource, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
  let L : LocalCtx := [(root, [])]
  let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
  let relay : Expr × Slot := (.var "relay", .function relaySource)
  let adapted : Expr × Slot := (.var "relay", .function relayTarget)
  let arg : Expr × Slot := (.var "inputBox", .whole (.callback supplied))
  have live : ∀ κ ∈ L.map Prod.fst, CallLifetime L κ [] := by
    intro κ member
    rcases List.mem_singleton.mp member with rfl
    exact .fromParents List.mem_cons_self (by simp)
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.callback supplied) (by decide) (by decide)
    (List.Perm.cons _ (List.perm_middle (l₁ := [frame, relay]) (l₂ := [])))
  have incl : ContextIncl L [] [arg, frame, relay] [adapted, arg, frame] :=
    .trans (.perm (List.perm_middle (l₁ := [arg, frame]) (l₂ := [])))
      (.frame [arg, frame] (.slot _ (.function (relay_subtype L))))
  apply Body.consequence (.refl _) (offered := []) (by simp [LocalTargets.Consequence]) incl
  apply Body.letCall (rest := [adapted, frame]) relayTarget () #v["inputBox"]
    (by decide) (by decide) (by decide) (by decide) (by simp) List.mem_cons_self live
  · simp [relayTarget, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.lifetime]
  · exact call_outlives_nil _ _
  · have take : ExtractInputs [adapted, arg, frame] [arg] [adapted, frame] :=
      .cons (.perm (.swap _ _ _)) .nil
    simpa [adapted, arg, relayTarget, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents, argumentContext]
      using take
  · unfold invokeReturned
    apply Body.forgetFunction (p := .var "relay") (scheme := relayTarget) (.perm (.swap _ _ _))
    apply Body.unpackValue (.callback returned) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.new (n := 1) (by decide)
    apply Body.intLiteral 23 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
      (.whole (.uninit 1) (.initialized .integer) rfl)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    let received : Expr × Slot := (.var "received", .function returnedScheme)
    apply Body.letCall (rest := [received, frame]) returnedScheme () #v["arg"]
      (by decide) (by decide) (by decide) (by decide) (by simp)
      (List.mem_cons_of_mem _ List.mem_cons_self) live
    · simp [returnedScheme, returned, CallbackScheme.toScheme, CallbackScheme.arity, SignatureArguments.toVector,
        SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.lifetime]
    · exact call_outlives_nil _ _
    · let input : Expr × Slot := (.var "arg", .whole (.initialized .integer))
      have take : ExtractInputs [input, received, frame] [input] [received, frame] :=
        .cons (.perm (.refl _)) .nil
      simpa [input, received, returnedScheme, returned, CallbackScheme.toScheme, CallbackScheme.arity,
        SignatureArguments.toVector, SignatureScheme.instantiate, Signature.slots, SignatureArgument.contents,
        argumentContext] using take
    · apply Body.forgetFunction (p := .var "received") (scheme := returned.toScheme) (.perm (.swap _ _ _))
      apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.HigherOrderClient
