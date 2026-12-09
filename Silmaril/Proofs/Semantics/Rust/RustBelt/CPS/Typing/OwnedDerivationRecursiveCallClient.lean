module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.RecursiveCallClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.RecursiveCallClient Lifetime

theorem flag_branch_steps (heap : Heap) (l : Operational.Location) (tag : Int) (arm : Expr)
    (cell : heap l = some ⟨.rst 0, .lit (.int tag)⟩)
    (nonnegative : 0 ≤ tag) (selected : [baseArm, recursiveArm][tag.toNat]? = some arm) :
    ∃ ready : Heap,
      ContextStep (.case (.read .na1 (.lit (.loc l))) [baseArm, recursiveArm]) heap
        (.case (.read .na2 (.lit (.loc l))) [baseArm, recursiveArm]) ready [] ∧
      ContextStep (.case (.read .na2 (.lit (.loc l))) [baseArm, recursiveArm]) ready
        (.case (.lit (.int tag)) [baseArm, recursiveArm]) heap [] ∧
      HeadStep (.case (.lit (.int tag)) [baseArm, recursiveArm]) heap arm heap [] := by
  let ready := heap.set l ⟨.rst 1, .lit (.int tag)⟩
  have read2 : ready l = some ⟨.rst (0 + 1), .lit (.int tag)⟩ := by simp [ready, Heap.set]
  have restored : ready.set l ⟨.rst 0, .lit (.int tag)⟩ = heap := by
    funext p
    by_cases h : p = l <;> simp [ready, Heap.set, h, cell]
  refine ⟨ready, .fill [.case [baseArm, recursiveArm]] (.readNa1 cell), ?_,
    .control (.case nonnegative selected)⟩
  have step := ContextStep.fill [.case [baseArm, recursiveArm]] (HeadStep.readNa2 read2)
  rw [restored] at step
  exact step

private abbrev selfSlot : Expr × Slot := (.var "self", .function scheme)
private abbrev flagSlot : Expr × Slot := (.var "flag", .whole (.initialized (.sum flags)))
private abbrev calleeScope : List String := ["self", "calleeReturn", "flag", "viewBox"]
private abbrev viewSlot (borrow : Lft) : Expr × Slot := (.var "viewBox", .whole (.unique borrow tagged))
private abbrev constraints (borrow call : Lft) : ExternalCtx := [(call, borrow), (call, borrow)]

private theorem base_derived (borrow call : Lft) :
    Body "calleeReturn" [(call, [])] calleeScope [flagSlot, selfSlot, viewSlot borrow] baseArm
      [] [(call, [])] (.unique borrow tagged) (constraints borrow call) := by
  unfold baseArm
  apply Body.delete (ty := .initialized (.sum flags)) (by decide) (.perm (.refl _))
  apply Body.forgetFunction (p := .var "self") (scheme := scheme) (.perm (.refl _))
  exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private theorem recursive_arm_derived (borrow call : Lft) :
    Body "calleeReturn" [(call, [])] calleeScope [flagSlot, selfSlot, viewSlot borrow] recursiveArm
      [] [(call, [])] (.unique borrow tagged) (constraints borrow call) := by
  unfold recursiveArm
  apply Body.delete (ty := .initialized (.sum flags)) (by decide) (.perm (.refl _))
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := flags) (tag := 0) (by decide) rfl (.refl _)
  apply Body.letCallWithInclusion (rest := [selfSlot]) scheme #v[borrow] #v["baseFlag", "viewBox"]
    (by decide) (by decide) (by decide) (by decide) (by simp [calleeScope])
    (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro k mem
    have same : k = call := by simpa using mem
    subst k
    exact .fromParents List.mem_cons_self (by simp)
  · intro κ mem
    have same : κ = borrow := by
      simpa [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
        SignatureArgument.mapLifetime, LifetimeRef.resolve, SignatureArgument.lifetime] using mem
    subst κ
    exact ⟨call, List.mem_cons_self, .externalEdge List.mem_cons_self⟩
  · simp [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil]
  · have inputs : argumentContext #v["baseFlag", "viewBox"] (scheme.instantiate #v[borrow]).slots =
        [(.var "baseFlag", .whole (.initialized (.sum flags))), viewSlot borrow] := by
      simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
        LifetimeRef.resolve, SignatureArgument.contents, argumentContext]
    rw [inputs]
    exact .cons (.perm (.refl _)) (.cons (.perm (.swap _ _ _)) .nil)
  · apply Body.forgetFunction (p := .var "self") (scheme := scheme) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private theorem callee_derived (selected : Vector Lft 1) (call : Lft) :
    let signature := scheme.instantiate selected
    Body "calleeReturn" [(call, [])] calleeScope
      (selfSlot :: argumentContext #v["flag", "viewBox"] signature.slots) recursiveBody
      [] [(call, [])] signature.result (signature.external call) := by
  simp [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
    LifetimeRef.resolve, SignatureArgument.contents, argumentContext, Signature.external,
    SignatureArgument.lifetime]
  unfold recursiveBody
  apply Body.caseOwn (variants := flags) [(baseArm, .whole), (recursiveArm, .whole)]
    (.var (by decide)) rfl (.perm (.swap _ _ _)) rfl
  intro index payload e mode lookup arm
  cases index with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact base_derived selected[0] call
  | succ index =>
    cases index with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      exact recursive_arm_derived selected[0] call
    | succ index => simp [flags] at lookup

private abbrev runSlot : Expr × Slot := (.var "run", .function scheme)
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 2))

theorem recursive_call_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.letRecFunction #v["flag", "viewBox"] scheme (by decide) (by decide) (by decide) (by decide)
  · exact callee_derived
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  apply Body.new (n := 1) (by decide)
  let blocked : Expr × Slot := (.var "owner", .blockedBox child tagged)
  apply Body.borrowBox (κ := child) (ty := tagged) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [_, _]) (l₂ := [runSlot])))
  apply Body.packUnique (κ := child) (ty := tagged) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := flags) (tag := 1) (by decide) rfl (.refl _)
  have childLive : CallLifetime [(child, []), (root, [])] child :=
    .fromParents List.mem_cons_self (by simp)
  apply Body.letCall (rest := [blocked, frame, runSlot]) scheme #v[child] #v["flag", "arg"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
  · intro k member
    have found : k = child ∨ k = root := by simpa using member
    rcases found with rfl | rfl
    · exact childLive
    · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  · simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes,
      SignatureArgument.mapLifetime, LifetimeRef.resolve, SignatureArgument.lifetime]
  · simp [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil]
  · have take : ExtractInputs [flagSlot, (.var "arg", .whole (.unique child tagged)), blocked, frame, runSlot]
        [flagSlot, (.var "arg", .whole (.unique child tagged))] [blocked, frame, runSlot] :=
      .cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil)
    simpa [scheme, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
      LifetimeRef.resolve, SignatureArgument.contents, argumentContext] using take
  · unfold useInstantiatedResult
    apply Body.unpackUnique (κ := child) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := child) (variants := [.unit]) [cleanup]
      (.var (by decide)) childLive (.perm (.refl _)) rfl
    intro index payload e lookup arm
    cases index with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := child) (.perm (.refl _))
      unfold cleanup
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, blocked, frame, runSlot]
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "run") (scheme := scheme) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ index => simp at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.RecursiveCallClient
