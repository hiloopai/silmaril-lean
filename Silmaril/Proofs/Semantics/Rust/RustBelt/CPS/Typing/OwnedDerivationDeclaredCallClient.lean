module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.DeclaredCallClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation OwnedDerivation.DeclaredCallClient Iris.Std Lifetime

private theorem callee_derived (selected : Vector Lft 2) (call : Lft) :
    let concrete := scheme.instantiate selected
    Body "calleeReturn" [(call, [])] ["calleeReturn", "longInput", "shortInput"]
      (argumentContext #v["longInput", "shortInput"] concrete.slots) calleeBody
      [] [(call, [])] concrete.result (concrete.external call) := by
  let long := selected[0]
  let short := selected[1]
  let E : ExternalCtx := [(short, long), (call, long), (call, short), (call, long)]
  simp [scheme, signature, SignatureScheme.instantiate, LifetimeRef.resolve, SignatureArgument.mapLifetime,
    Signature.slots, SignatureArgument.contents, argumentContext, Signature.external,
    SignatureArgument.lifetime]
  change Body "calleeReturn" [(call, [])] ["calleeReturn", "longInput", "shortInput"]
    [(.var "longInput", .whole (.unique long tagged)), (.var "shortInput", .whole (.unique short tagged))]
    calleeBody [] [(call, [])] (.unique long tagged) E
  unfold calleeBody
  apply Body.unpackUnique (κ := long) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
  apply Body.delete (ty := .unique short tagged) (by decide)
    (.perm (List.perm_middle (l₁ := [_, _]) (l₂ := [])))
  apply Body.newLifetime [short]
  intro child
  let current : LocalCtx := [(child, [short]), (call, [])]
  have incl : LifetimeInclusion current E child long :=
    .trans (.localParent List.mem_cons_self List.mem_cons_self) (.externalEdge List.mem_cons_self)
  have shortLive : CallLifetime current short E :=
    .fromExternal (κ := call) (by simp [E])
      (.fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp))
  have childLive : CallLifetime current child E :=
    .fromParents List.mem_cons_self (by simpa using shortLive)
  apply Body.reborrowUnique (short := child) (long := long) (ty := tagged)
    (.var (by decide)) incl (.perm (.refl _))
  apply Body.caseUnique (κ := child) (variants := [.unit]) [returnRecovered]
    (.var (by decide)) childLive (.perm (.refl _)) rfl
  intro i payload e lookup arm
  cases i with
  | zero =>
    cases Option.some.inj arm
    apply Body.releaseUnique (κ := child) (.perm (.refl _))
    unfold returnRecovered
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock]
    apply Body.packUnique (κ := long) (ty := tagged) (by decide) (by decide) (.swap _ _ _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  | succ i => simp at lookup

private theorem inclusion_preserves {L : LocalCtx} {E : ExternalCtx} {short long : Lft}
    (incl : LifetimeInclusion L E short long) (P : Lft → Prop)
    (localStep : ∀ {a parents b}, (a, parents) ∈ L → b ∈ parents → P a → P b)
    (externalStep : ∀ {a b}, (a, b) ∈ E → P a → P b) (start : P short) : P long := by
  induction incl with
  | refl => exact start
  | localParent entry member => exact localStep entry member start
  | externalEdge edge => exact externalStep edge start
  | trans _ _ first second => exact second (first start)

theorem reversed_call_outlives_rejected (long : Lft) (atom : AtomicLft) :
    let short := lifetimeWithParents [long] atom
    ¬ CallOutlives [(short, [long]), (long, [])] [] (scheme.instantiate #v[short, long]).declaredOutlives := by
  intro short witnessed
  have backwards : LifetimeInclusion [(short, [long]), (long, [])] [] long short :=
    witnessed (long, short) List.mem_cons_self
  have distinct : long ≠ short := caller_instantiations_distinct long atom
  have stay : short = long := inclusion_preserves backwards (· = long)
    (fun {a parents b} entry member equal => by
      subst a
      have empty : parents = [] := by simpa [distinct] using entry
      simp [empty] at member)
    (fun edge _ => nomatch edge) rfl
  exact distinct stay.symm

private abbrev functionSlot : Expr × Slot := (.var "reborrow", .function scheme)
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 2))
private abbrev longBlocked (long : Lft) : Expr × Slot := (.var "longOwner", .blockedBox long tagged)
private abbrev shortBlocked (short : Lft) : Expr × Slot := (.var "shortOwner", .blockedBox short tagged)
private abbrev longArg (long : Lft) : Expr × Slot := (.var "longArg", .whole (.unique long tagged))
private abbrev shortArg (short : Lft) : Expr × Slot := (.var "shortArg", .whole (.unique short tagged))

theorem declared_call_derived : MainDerivation "return" body := by
  intro root
  unfold body
  apply Body.letFunction #v["longInput", "shortInput"] scheme (by decide) (by decide) (by decide)
  · exact callee_derived
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro long
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (κ := long) (ty := tagged) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [_, _, _]) (l₂ := [functionSlot])))
  apply Body.packUnique (κ := long) (ty := tagged) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  apply Body.newLifetimeWithAtom [long]
  intro atom
  let short := lifetimeWithParents [long] atom
  let current : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have longLive : CallLifetime current long :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have shortLive : CallLifetime current short :=
    .fromParents List.mem_cons_self (by simpa using longLive)
  have keys : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (κ := short) (ty := tagged) (.var (by decide))
    (.perm (List.perm_middle (l₁ := [_, _, _, _]) (l₂ := [functionSlot])))
  apply Body.packUnique (κ := short) (ty := tagged) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  let saved : OwnedDerivation.Context := [shortBlocked short, longBlocked long, frame, functionSlot]
  apply Body.letCall (rest := saved) scheme #v[long, short] #v["longArg", "shortArg"]
    (by decide) (by decide) (by decide) (by decide) (by simp) (by simp)
  · intro k member
    have found : k = short ∨ k = long ∨ k = root := by simpa using member
    rcases found with rfl | rfl | rfl
    · exact shortLive
    · exact longLive
    · exact .fromParents (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
  · simp [scheme, signature, SignatureScheme.instantiate, Signature.borrowLifetimes,
      SignatureArgument.mapLifetime, LifetimeRef.resolve, SignatureArgument.lifetime, short]
  · intro edge mem
    have same : edge = (short, long) := by
      simpa [scheme, signature, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve] using mem
    cases same
    exact .localParent (parents := [long]) List.mem_cons_self List.mem_cons_self
  · have take : ExtractInputs [shortArg short, shortBlocked short, longArg long, longBlocked long, frame, functionSlot]
          [longArg long, shortArg short] saved :=
        .cons (.perm (List.perm_middle (l₁ := [_, _]) (l₂ := [longBlocked long, frame, functionSlot])))
          (.cons (.perm (.refl _)) .nil)
    simpa [scheme, signature, SignatureScheme.instantiate, Signature.slots, SignatureArgument.mapLifetime,
      LifetimeRef.resolve, SignatureArgument.contents, argumentContext] using take
  · unfold useInstantiatedResult
    apply Body.unpackUnique (κ := long) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := long) (variants := [.unit]) [finish]
      (.var (by decide)) longLive (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := long) (.perm (.refl _))
      unfold finish
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, saved, shortBlocked, longBlocked, keys]
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock]
      apply Body.delete (ty := .initialized tagged) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "reborrow") (scheme := scheme) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.DeclaredCallClient
