module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ProjectionClient.Defs

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Iris.Std Lifetime
open Typing OwnedDerivation OwnedDerivation.ProjectionClient

private theorem project_field_derived (κ call : Lifetime.Lft) :
    Body "calleeReturn" [(call, [])] ["calleeReturn", "input"]
      [(.var "input", .whole (.unique κ (.product fields)))] projectField []
      [(call, [])] (.unique κ tagged) ((scheme.instantiate #v[κ]).external call) := by
  unfold projectField
  apply Body.unpackUnique (κ := κ) (ty := .product fields) (by decide) (by decide) (.perm (.refl _))
  apply Body.letpath (slot := .unique κ tagged) (by decide) (.offset (.var (by decide)))
  · apply Extract.splitUniqueProduct (p := .var "product") (fields := fields) (.refl _)
    exact List.perm_middle (l₁ := [_, _]) (l₂ := [])
  · apply Body.releaseUnique (p := productOffsetPath (.var "product") 0) (κ := κ) (ty := first)
      (.perm (.swap _ _ _))
    apply Body.releaseUnique (p := productOffsetPath (.var "product") 1) (κ := κ) (ty := .unit)
      (.perm (.swap _ _ _))
    apply Body.packUnique (κ := κ) (ty := tagged) (by decide) (by decide) (.swap _ _ _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))

private abbrev owner : Expr := .var "owner"
private abbrev functionSlot {n : Nat} (s : FunctionScheme n) : Expr × Slot := (.var "project", .function s)
private abbrev fn : Expr × Slot := functionSlot scheme
private abbrev frame : Expr × Slot := (.var "frame", .whole (.uninit 3))
private abbrev scope : List String := ["owner", "frame", "project", "return"]

private theorem borrow_and_call_derived (parent : Lifetime.Lft) :
    Body "return" [(parent, [])] scope
      [(owner, .whole (.initialized (.product fields))), frame, fn] borrowAndCall := by
  unfold borrowAndCall
  apply Body.newLifetime []
  intro κ
  let blocked : Expr × Slot := (owner, .blockedBox κ (.product fields))
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (p := owner) (κ := κ) (.var (by decide)) (.perm (.swap _ _ _))
  apply Body.packUnique (κ := κ) (ty := .product fields) (by decide) (by decide)
    ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
  have live : CallLifetime [(κ, []), (parent, [])] κ := .fromParents List.mem_cons_self (by simp)
  apply Body.letCall (declared := by simp [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil])
    (rest := [blocked, frame, fn]) scheme #v[κ] #v["arg"]
    (by decide) (by decide) (by decide) (by decide) (by simp [scope]) (by simp [fn])
  · intro k found
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.mem_nil_iff, or_false] at found
    rcases found with rfl | rfl
    · exact live
    · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  · simp [scheme, SignatureScheme.instantiate, Signature.borrowLifetimes, SignatureArgument.mapLifetime,
      LifetimeRef.resolve, SignatureArgument.lifetime]
  · have take : ExtractInputs
          [(.var "arg", .whole (.unique κ (.product fields))), blocked, frame, fn]
          [(.var "arg", .whole (.unique κ (.product fields)))] [blocked, frame, fn] :=
        .cons (.perm (.refl _)) .nil
    simpa [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
      Signature.slots, SignatureArgument.contents, argumentContext] using take
  · unfold inspectResult
    apply Body.unpackUnique (κ := κ) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := κ) (variants := [.unit]) [cleanup]
      (.var (by decide)) live (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := κ) (.perm (.refl _))
      unfold cleanup
      apply Body.endLifetime
      simp [unblockContext, Slot.unblock, blocked, frame, fn]
      apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "project") (scheme := scheme) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp at lookup

private theorem init_fields_derived {n : Nat} {s : FunctionScheme n} {parent : Lifetime.Lft} {next : Expr}
    (tail : Body "return" [(parent, [])] scope
      [(owner, .whole (.initialized (.product fields))), frame, functionSlot s] next) :
    Body "return" [(parent, [])] scope (caseParts owner 2 inputVariants .unit ++ [frame, functionSlot s])
      (initFieldSlices next) := by
  unfold initFieldSlices
  apply Body.sumUnitSlice (p := productOffsetPath owner 0) (n := 2) (variants := [.unit, .unit]) (tag := 1)
    (.offset (.var (by decide))) rfl (.perm (.refl _))
  apply Body.sumUnitSlice (p := productOffsetPath owner 1) (n := 2) (variants := [.unit]) (tag := 0)
    (.offset (.var (by decide))) rfl
  · exact .perm (List.perm_middle (l₁ := [_, _]) (l₂ := [frame, functionSlot s]))
  refine Body.productContext (ProductContext.merge (p := owner)
    (owner := .whole (.initialized (.product fields))) (fields := fields) (frame := [frame, functionSlot s])
    rfl (by simp [fields]) ?_) ?_
  · exact (List.perm_middle (l₁ := [_, _]) (l₂ := [frame, functionSlot s])).symm
  · exact tail

private theorem with_product_derived {n : Nat} {s : FunctionScheme n} {parent : Lifetime.Lft} {next : Expr}
    (tail : Body "return" [(parent, [])] scope
      [(owner, .whole (.initialized (.product fields))), frame, functionSlot s] next) :
    Body "return" [(parent, [])] ["project", "return"] [functionSlot s] (withProduct next) := by
  unfold withProduct
  apply Body.new (n := 3) (by decide)
  apply Body.new (n := 2) (by decide)
  apply Body.sumUnit (variants := inputVariants) (tag := 0) (by decide) rfl (.refl _)
  apply Body.caseOwn (variants := inputVariants) [(_, .split), (_, .whole)]
    (.var (by decide)) rfl (.perm (.refl _)) rfl
  intro i payload e mode lookup arm
  cases i with
  | zero =>
    have same : payload = .unit := (Option.some.inj lookup).symm
    subst payload
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
    exact init_fields_derived tail
  | succ i =>
    cases i with
    | zero =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj arm)
      apply Body.delete (ty := .initialized (.sum inputVariants)) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
      apply Body.forgetFunction (p := .var "project") (scheme := s) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
    | succ i => simp [inputVariants] at lookup

theorem projected_call_derived : MainDerivation "return" projectedCallBody := by
  intro parent
  unfold projectedCallBody
  apply Body.letFunction #v["input"] scheme (by decide) (by decide) (by decide)
  · intro selected call
    change Vector Lifetime.Lft 1 at selected
    simpa [scheme, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
      Signature.slots, SignatureArgument.contents, argumentContext, Signature.external,
      Signature.borrowLifetimes, SignatureArgument.lifetime] using project_field_derived selected[0] call
  · exact with_product_derived (borrow_and_call_derived parent)

private abbrev fieldPath : Expr := productOffsetPath owner 1
private abbrev firstPath : Expr := productOffsetPath owner 0
private abbrev siblings (long : Lft) : OwnedDerivation.Context :=
  [(firstPath, .unique long first), (fieldPath, .unique long .unit)]
private abbrev blockedOwner (long : Lft) : Expr × Slot :=
  (owner, .blockedBox long (.product fields))
private abbrev roundTripSlot : Expr × Slot := functionSlot lifetimeRoundTrip
private abbrev parentFrame (long : Lft) : OwnedDerivation.Context :=
  siblings long ++ [blockedOwner long, frame, roundTripSlot]
private abbrev resultScope : List String := ["returned", "result", "shortView", "arg"] ++ scope

private theorem restored_field_derived (long root : Lft) :
    Body "return" [(root, [])] resultScope ((fieldPath, .unique long tagged) :: parentFrame long)
      (.case (.read .na1 fieldPath) [cleanup]) [] [(long, []), (root, [])] := by
  apply Body.caseUnique (κ := long) (variants := [.unit]) [cleanup] (.offset (.var (by decide)))
    (.fromParents List.mem_cons_self (by simp)) (.perm (.refl _)) rfl
  intro i payload e lookup arm
  cases i with
  | zero =>
    cases Option.some.inj arm
    apply Body.releaseUnique (p := fieldPath) (κ := long) (ty := tagged) (.perm (.refl _))
    apply Body.releaseUnique (p := firstPath) (κ := long) (ty := first) (.perm (.refl _))
    apply Body.releaseUnique (p := fieldPath) (κ := long) (ty := .unit) (.perm (.refl _))
    unfold cleanup
    apply Body.endLifetime
    simp [unblockContext, Slot.unblock, blockedOwner, frame, roundTripSlot]
    apply Body.delete (ty := .initialized (.product fields)) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 3) (by decide) (.perm (.refl _))
    apply Body.forgetFunction (p := .var "project") (scheme := lifetimeRoundTrip) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  | succ i => simp at lookup

private theorem reborrow_and_call_derived (root : Lft) :
    Body "return" [(root, [])] scope
      [(owner, .whole (.initialized (.product fields))), frame, roundTripSlot] reborrowAndCall := by
  unfold reborrowAndCall
  apply Body.newLifetime []
  intro long
  apply Body.newLifetimeWithAtom [long]
  intro atom
  let short := lifetimeWithParents [long] atom
  let current : LocalCtx := [(short, [long]), (long, []), (root, [])]
  have distinctKeys : intersectionKey long ≠ intersectionKey short := by
    intro equal
    apply caller_instantiations_distinct long atom
    simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
  have longLive : CallLifetime current long :=
    .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
  have shortLive : CallLifetime current short :=
    .fromParents List.mem_cons_self (by simpa using longLive)
  let arg : Expr × Slot := (.var "arg", .whole (.uninit 1))
  let blockedField : Expr × Slot := (fieldPath, .blockedUnique short long tagged)
  let saved : OwnedDerivation.Context := blockedField :: parentFrame long
  apply Body.new (n := 1) (by decide)
  apply Body.borrowBox (p := owner) (κ := long) (.var (by decide)) (.perm (.swap _ _ _))
  apply Body.reborrowUnique (p := fieldPath) (short := short) (long := long) (ty := tagged)
    (.offset (.var (by decide))) (.localParent (parents := [long]) List.mem_cons_self List.mem_cons_self)
  · apply Extract.splitUniqueProduct (p := owner) (fields := fields) (.refl _)
    exact List.perm_middle (l₁ := siblings long) (l₂ := [])
  · apply Body.letpath (slot := .unique short tagged) (by decide)
      (.offset (.var (by decide))) (.perm (.refl _))
    let child : Expr × Slot := (.var "shortView", .unique short tagged)
    have placeArg : ([child, blockedField] ++ siblings long ++ [blockedOwner long, arg, frame, roundTripSlot]).Perm
        (arg :: child :: saved) :=
      List.perm_middle (l₁ := [child, blockedField] ++ siblings long ++ [blockedOwner long])
        (l₂ := [frame, roundTripSlot])
    apply Body.packUnique (κ := short) (ty := tagged) (by decide) (by decide) placeArg
    apply Body.letCall (declared := by simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil])
      (rest := saved) lifetimeRoundTrip #v[short] #v["arg"]
      (by decide) (by decide) (by decide) (by decide) (by simp [scope]) (by simp [saved, parentFrame])
    · intro k found
      have member : k = short ∨ k = long ∨ k = root := by simpa using found
      rcases member with rfl | rfl | rfl
      · exact shortLive
      · exact longLive
      · exact .fromParents (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
    · simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
        Signature.borrowLifetimes, SignatureArgument.lifetime, short]
    · have take : ExtractInputs ((.var "arg", .whole (.unique short tagged)) :: saved)
          [(.var "arg", .whole (.unique short tagged))] saved :=
        .cons (.perm (.refl _)) .nil
      simpa [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
        Signature.slots, SignatureArgument.contents, argumentContext, tagged] using take
    · unfold useInstantiatedResult
      apply Body.unpackUnique (κ := short) (ty := tagged) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.caseUnique (κ := short) (variants := [.unit]) [inspectRestoredField]
        (.var (by decide)) shortLive (.perm (.refl _)) rfl
      intro i payload e lookup arm
      cases i with
      | zero =>
        cases Option.some.inj arm
        apply Body.releaseUnique (κ := short) (.perm (.refl _))
        unfold inspectRestoredField
        apply Body.endLifetime
        simpa [unblockContext, Slot.unblock, saved, parentFrame, blockedField, siblings,
          blockedOwner, frame, roundTripSlot, distinctKeys] using restored_field_derived long root
      | succ i => simp at lookup

theorem reborrow_call_derived : MainDerivation "return" reborrowCallBody := by
  intro root
  unfold reborrowCallBody
  apply Body.letFunction #v["input"] lifetimeRoundTrip (by decide) (by decide) (by decide)
  · intro selected call
    change Vector Lft 1 at selected
    simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
      Signature.slots, SignatureArgument.contents, argumentContext]
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · exact with_product_derived (reborrow_and_call_derived root)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ProjectionClient
