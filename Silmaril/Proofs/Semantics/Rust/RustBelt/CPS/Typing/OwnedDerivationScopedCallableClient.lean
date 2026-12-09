module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ScopedCallableClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.ScopedCallableClient Lifetime

attribute [local simp] SignatureScheme.instantiate ScopedArguments.subst ScopedArguments.toVector
  ScopedType.subst RecursiveBody.mapLifetime Signature.slots SignatureArgument.contents
  scopedContents scopedDataCore dataToCore ScopedPayload.requirements ScopedType.requirements RecursiveBody.requirements
  SignatureBinder.fixedRef

private theorem identity_body (outer : Lft) (selected : Vector Lft 1) (call : Lft) :
    let sig := (SignatureScheme.recursiveCallable (signature outer)).instantiate selected
    Body "ret" [(call, [])] ["ret", "input"] (argumentContext #v["input"] sig.slots)
      (.app (.var "ret") [.var "input"]) [] [(call, [])] sig.result (sig.external call) := by
  dsimp
  apply Body.returnBox (by decide) (by decide)
  apply Extract.perm (hasty := rfl)
  simp [signature, argumentContext]

theorem derived : MainDerivation "return" body := by
  intro outer
  unfold body identity
  apply Body.newLifetime [outer]
  intro inner
  let L : LocalCtx := [(inner, [outer]), (outer, [])]
  let contract := signature outer
  let scheme : FunctionScheme 1 := .recursiveCallable contract
  let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
  let indirect : Expr × Slot := (.var "indirect", .function scheme)
  let arg : Expr × Slot := (.var "argumentBox", .whole (.recursiveCallable contract))
  apply Body.new (n := 2) (by decide)
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide) (identity_body outer)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.recursiveCallable contract) (by decide) (by decide) (.refl _)
  apply Body.unpackValue (.recursiveCallable contract) (by decide) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide) (identity_body outer)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.recursiveCallable contract) (by decide) (by decide) (.refl _)
  apply Body.letCall (rest := [indirect, frame]) scheme #v[inner] #v["argumentBox"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (List.mem_cons_of_mem _ List.mem_cons_self)
  · change ∀ κ ∈ L.map Prod.fst, CallLifetime L κ []
    have outerLive : CallLifetime L outer [] := .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    intro κ member
    have hit : κ = inner ∨ κ = outer := by simpa [L] using member
    rcases hit with rfl | rfl
    · exact .fromParents List.mem_cons_self (by simp [outerLive])
    · exact outerLive
  · simp [scheme, contract, signature, Signature.borrowLifetimes]
  · have edge : contract.declaredAt #v[inner] = [(inner, outer)] := by
      exact (RecursiveCallable.declaredAt_eq (signature outer) #v[inner]).trans rfl
    intro pair member
    have single : pair ∈ contract.declaredAt #v[inner] := by
      simpa [scheme, contract, signature] using member
    rw [edge] at single
    rcases List.mem_singleton.mp single with rfl
    exact .localParent List.mem_cons_self List.mem_cons_self
  · have take : ExtractInputs [arg, indirect, frame] [arg] [indirect, frame] :=
      .cons (.perm (.refl _)) .nil
    simpa [scheme, contract, signature, argumentContext, arg, Contents.recursiveCallable, indirect, frame]
      using take
  · unfold finish
    apply Body.delete (ty := .recursiveCallable contract) (by decide) (.perm (.refl _))
    apply Body.endLifetime
    apply Body.forgetFunction (p := .var "indirect") (scheme := scheme) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem mixed_external (outer selected fresh : Lft) :
    ((SignatureScheme.recursiveCallable (mixedSignature outer)).instantiate #v[selected]).external fresh =
      [(selected, outer), (fresh, selected), (fresh, selected)] := by
  have chosen : #v[outer, selected].get 1 = selected := rfl
  have declared := (RecursiveCallable.declaredAt_eq (mixedSignature outer) #v[selected]).trans
    (show _ = [(selected, outer)] from rfl)
  simp [mixedSignature, Signature.external, RecursiveCallable.close, LifetimeSubstitution.apply,
    LifetimeRef.resolve, chosen] at declared ⊢
  rw [declared]
  rfl

private theorem mixed_function_derived (outer : Lft) (selected : Vector Lft 1) (call : Lft) :
    let sig := (SignatureScheme.recursiveCallable (mixedSignature outer)).instantiate selected
    Body "ret" [(call, [])] ["ret", "selfBox", "viewBox"]
      (argumentContext #v["selfBox", "viewBox"] sig.slots) passView
      [] [(call, [])] sig.result (sig.external call) := by
  dsimp
  simp [mixedSignature, argumentContext, RecursiveCallable.close, LifetimeSubstitution.apply, LifetimeRef.resolve]
  unfold passView
  apply Body.delete (ty := .recursiveCallable (mixedSignature outer)) (by decide) (.perm (.refl _))
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

theorem mixed_derived : MainDerivation "return" mixedBody := by
  intro outer
  unfold mixedBody mixedFunction
  apply Body.new (n := 2) (by decide)
  apply Body.new (n := 1) (by decide)
  apply Body.intLiteral 11 (by decide)
  apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide))
    (.whole (.uninit 1) (.initialized .integer) rfl)
    (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
  apply Body.newLifetime [outer]
  intro inner
  have selectedIndex : #v[outer, inner].get 1 = inner := rfl
  let L : LocalCtx := [(inner, [outer]), (outer, [])]
  let head := mixedSignature outer
  let scheme : FunctionScheme 2 := .recursiveCallable head
  let frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
  let receiver : Expr × Slot := (.var "receiver", .function scheme)
  let selfArg : Expr × Slot := (.var "selfArg", .whole (.recursiveCallable head))
  let viewArg : Expr × Slot := (.var "viewArg", .whole (.unique inner .integer))
  let blocked : Expr × Slot := (.var "owner", .blockedBox inner .integer)
  have outerLive : CallLifetime L outer [] := .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have innerLive : CallLifetime L inner [] := .fromParents List.mem_cons_self (by simp [outerLive])
  apply Body.letFunction #v["selfBox", "viewBox"] scheme (by decide) (by decide) (by decide) (mixed_function_derived outer)
  apply Body.letFunction #v["selfBox", "viewBox"] scheme (by decide) (by decide) (by decide) (mixed_function_derived outer)
  apply Body.new (n := 1) (by decide)
  apply Body.packValue (.recursiveCallable head) (by decide) (by decide) (.refl _)
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (κ := inner) (ty := .integer) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [_, selfArg, receiver]) (l₂ := [frame])))
  apply Body.packUnique (κ := inner) (ty := .integer) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  apply Body.letCall (rest := [blocked, receiver, frame]) scheme #v[inner] #v["selfArg", "viewArg"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp [receiver])
  · intro κ member
    have hit : κ = inner ∨ κ = outer := by simpa using member
    rcases hit with rfl | rfl
    · exact innerLive
    · exact outerLive
  · simp [scheme, head, mixedSignature, Signature.borrowLifetimes,
      RecursiveCallable.close, LifetimeSubstitution.apply, LifetimeRef.resolve, selectedIndex]
  · intro pair member
    have edge : head.declaredAt #v[inner] = [(inner, outer)] := by
      exact (RecursiveCallable.declaredAt_eq (mixedSignature outer) #v[inner]).trans rfl
    have single : pair ∈ head.declaredAt #v[inner] := by
      simpa [scheme, head, mixedSignature, RecursiveCallable.close, LifetimeSubstitution.apply,
        LifetimeRef.resolve] using member
    rw [edge] at single
    rcases List.mem_singleton.mp single with rfl
    exact .localParent List.mem_cons_self List.mem_cons_self
  · have take : ExtractInputs [viewArg, blocked, selfArg, receiver, frame] [selfArg, viewArg] [blocked, receiver, frame] :=
      .cons (.perm (List.perm_middle (l₁ := [viewArg, blocked]) (l₂ := [receiver, frame]))) (.cons (.perm (.refl _)) .nil)
    simpa [scheme, head, mixedSignature, argumentContext, RecursiveCallable.close, LifetimeSubstitution.apply,
      LifetimeRef.resolve, selectedIndex, Contents.ofCore, Contents.recursiveCallable, selfArg, viewArg, receiver,
      blocked, frame] using take
  · unfold useView
    apply Body.unpackUnique (κ := inner) (ty := .integer) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.intLiteral 37 (by decide)
    apply Body.assign (.layout .integer rfl) (.var (by decide)) (.var (by decide)) (.unique inner .integer innerLive)
      (.cons (.perm (.swap _ _ _)) (.cons (.perm (.refl _)) .nil))
    apply Body.releaseUnique (κ := inner) (.perm (.refl _))
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock, blocked, receiver, frame]
    apply Body.delete (ty := .initialized .integer) (by decide) (.perm (.refl _))
    apply Body.forgetFunction (p := .var "receiver") (scheme := scheme) (.perm (.refl _))
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ScopedCallableClient
