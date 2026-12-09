module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.CallClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation

open Silmaril.Semantics.Rust.RustBelt
open CPS CPS.Typing CPS.Typing.OwnedDerivation

theorem ordinary_call_derived : MainDerivation "return" ordinaryCallBody := by
  intro parent
  unfold ordinaryCallBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.letFunction #v["input"] (.fixed moveBoxSignature) (by decide) (by decide) (by decide)
  · intro _ κ
    simp [moveBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext]
    unfold moveBoxFunctionBody
    apply Body.new (n := 1) (by decide)
    apply Body.move (dst := "moved") (src := "input") (ty := .initialized (.sum [.unit]))
      (by decide) (by decide) (.refl _)
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.newLifetime [parent]
    intro child
    apply Body.letCall (declared := call_outlives_nil _ _)
      (rest := [(.var "moveBox", .function (.fixed moveBoxSignature)), (.var "frame", .whole (.uninit 2))])
      (.fixed moveBoxSignature) () #v["arg"] (by decide) (by decide) (by decide)
      (by simp) (by simp) List.mem_cons_self
    · intro κ mem
      have parentLive : CallLifetime [(child, [parent]), (parent, [])] parent :=
        .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
      have entries : κ = child ∨ κ = parent := by simpa using mem
      rcases entries with rfl | rfl
      · apply CallLifetime.fromParents List.mem_cons_self
        intro lifetime member
        cases List.mem_singleton.mp member
        exact parentLive
      · exact parentLive
    · simp [moveBoxSignature, Signature.borrowLifetimes, SignatureScheme.instantiate, SignatureArgument.lifetime]
    · simpa [moveBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) .nil :
          ExtractInputs _ [(.var "arg", .whole (.initialized (.sum [.unit])))] _)
    · apply Body.endLifetime
      apply Body.forgetFunction (p := .var "moveBox") (scheme := .fixed moveBoxSignature) (.perm (.swap _ _ _))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem borrowed_call_derived : MainDerivation "return" borrowedCallBody := by
  intro parent
  unfold borrowedCallBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  let sig := borrowedBoxSignature child
  apply Body.letFunction #v["input"] (.fixed sig) (by decide) (by decide) (by decide)
  · intro _ call
    simp [sig, borrowedBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext]
    unfold borrowedBoxFunctionBody
    apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    have live : CallLifetime [(call, [])] child (sig.external call) :=
      .fromExternal (κ := call) (by
        simp [sig, borrowed_box_signature_external])
        (.fromParents List.mem_cons_self (by simp))
    apply Body.caseUnique (κ := child) (variants := [.unit]) [borrowedBoxReturn]
      (.var (by decide)) live (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := child) (.perm (.refl _))
      unfold borrowedBoxReturn
      apply Body.new (n := 1) (by decide)
      apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
      exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
    | succ i => simp at lookup
  · apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := child) (ty := .sum [.unit]) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "argument", .whole (.uninit 1)),
        (.var "readBox", .function (.fixed sig)), (.var "frame", .whole (.uninit 2))]) (l₂ := [])))
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.letCall (declared := call_outlives_nil _ _)
      (rest := [(.var "owner", .blockedBox child (.sum [.unit])), (.var "readBox", .function (.fixed sig)),
        (.var "frame", .whole (.uninit 2))])
      (.fixed sig) () #v["argument"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    · intro κ member
      have found : κ = child ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl
      · exact .fromParents List.mem_cons_self (by simp)
      · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    · simp [sig, borrowedBoxSignature, Signature.borrowLifetimes, SignatureScheme.instantiate, SignatureArgument.lifetime]
    · simpa [sig, borrowedBoxSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm (.refl _)) .nil :
          ExtractInputs _ [(.var "argument", .whole (.unique child (.sum [.unit])))] _)
    · apply Body.endLifetime
      simp [unblockContext, Slot.unblock]
      apply Body.forgetFunction (p := .var "readBox") (scheme := .fixed sig)
        (.perm ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

theorem returned_borrow_derived : MainDerivation "return" returnedBorrowBody := by
  intro parent
  unfold returnedBorrowBody
  apply Body.new (n := 1) (by decide)
  apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
  apply Body.new (n := 2) (by decide)
  apply Body.newLifetime []
  intro child
  let sig := returnedBorrowSignature child
  apply Body.letFunction #v["input"] (.fixed sig) (by decide) (by decide) (by decide)
  · intro _ call
    simp [sig, returnedBorrowSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext]
    unfold returnedBorrowFunctionBody
    apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.new (n := 1) (by decide)
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.refl _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := child) (ty := .sum [.unit]) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "argument", .whole (.uninit 1)),
        (.var "roundTrip", .function (.fixed sig)), (.var "frame", .whole (.uninit 2))]) (l₂ := [])))
    apply Body.packUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.letCall (declared := call_outlives_nil _ _)
      (rest := [(.var "owner", .blockedBox child (.sum [.unit])), (.var "roundTrip", .function (.fixed sig)),
        (.var "frame", .whole (.uninit 2))])
      (.fixed sig) () #v["argument"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
    · intro κ member
      have found : κ = child ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl
      · exact .fromParents List.mem_cons_self (by simp)
      · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    · simp [sig, returnedBorrowSignature, Signature.borrowLifetimes, SignatureScheme.instantiate, SignatureArgument.lifetime]
    · simpa [sig, returnedBorrowSignature, Signature.slots, SignatureScheme.instantiate, SignatureArgument.contents, argumentContext] using
        (ExtractInputs.cons (.perm (.refl _)) .nil :
          ExtractInputs _ [(.var "argument", .whole (.unique child (.sum [.unit])))] _)
    · apply Body.unpackUnique (κ := child) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.caseUnique (κ := child) (variants := [.unit]) [returnedBorrowCleanup]
        (.var (by decide)) (.fromParents List.mem_cons_self (by simp)) (.perm (.refl _)) rfl
      intro i payload e lookup arm
      cases i with
      | zero =>
        cases Option.some.inj arm
        apply Body.releaseUnique (κ := child) (.perm (.refl _))
        unfold returnedBorrowCleanup
        apply Body.endLifetime
        simp [unblockContext, Slot.unblock]
        apply Body.forgetFunction (p := .var "roundTrip") (scheme := .fixed sig) (.perm (.swap _ _ _))
        apply Body.delete (ty := .initialized (.sum [.unit])) (by decide) (.perm (.refl _))
        apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp at lookup

open Iris.Std Lifetime

theorem caller_instantiations_distinct (left : Lft) (atom : AtomicLft) :
    left ≠ lifetimeWithParents [left] atom := by
  induction left using ListPerm.ind with
  | mk names =>
    intro equal
    simp only [lifetimeWithParents, List.foldr_cons, List.foldr_nil, lft_intersect,
      static, disjUnion_empty_right] at equal
    change ListPerm.ofList names = ListPerm.ofList (names ++ [atom]) at equal
    have perm : names.Perm (names ++ [atom]) := Quotient.exact equal
    simpa using perm.length_eq

theorem lifetime_instantiation_derived : MainDerivation "return" lifetimeInstantiationBody := by
  intro parent
  unfold lifetimeInstantiationBody
  apply Body.letFunction #v["input"] lifetimeRoundTrip (by decide) (by decide) (by decide)
  · intro selected call
    change Vector Lft 1 at selected
    simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve, Signature.slots,
      SignatureArgument.contents, argumentContext]
    unfold returnedBorrowFunctionBody
    apply Body.unpackUnique (κ := selected[0]) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.refl _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.new (n := 1) (by decide)
    apply Body.packUnique (κ := selected[0]) (ty := .sum [.unit]) (by decide) (by decide) (.refl _)
    exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
  · apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
    apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
    apply Body.newLifetime []
    intro left
    let tag : Layout := .sum [.unit]
    let fn : CPS.Expr × Slot := (.var "roundTrip", .function lifetimeRoundTrip)
    let leftBlocked : CPS.Expr × Slot := (.var "leftOwner", .blockedBox left tag)
    let leftInput : CPS.Expr × Slot := (.var "leftArg", .whole (.unique left tag))
    apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := left) (ty := tag) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "leftArg", .whole (.uninit 1)),
        (.var "rightOwner", .whole (.initialized tag))]) (l₂ := [fn])))
    apply Body.packUnique (κ := left) (ty := tag) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.newLifetimeWithAtom [left]
    intro atom
    let right := lifetimeWithParents [left] atom
    have distinctKeys : intersectionKey left ≠ intersectionKey right := by
      intro equal
      apply caller_instantiations_distinct left atom
      simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
    let rightBlocked : CPS.Expr × Slot := (.var "rightOwner", .blockedBox right tag)
    apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := right) (ty := tag) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "rightArg", .whole (.uninit 1)), leftInput, leftBlocked]) (l₂ := [fn])))
    apply Body.packUnique (κ := right) (ty := tag) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    have leftLive : CallLifetime [(right, [left]), (left, []), (parent, [])] left :=
      .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    have rightLive : CallLifetime [(right, [left]), (left, []), (parent, [])] right :=
      .fromParents List.mem_cons_self (by simpa using leftLive)
    apply Body.letCall (declared := by simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil])
      (rest := [rightBlocked, leftInput, leftBlocked, fn])
      lifetimeRoundTrip #v[right] #v["rightArg"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp [fn])
    · intro κ member
      have found : κ = right ∨ κ = left ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl | rfl
      · exact rightLive
      · exact leftLive
      · exact .fromParents (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
    · simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
        Signature.borrowLifetimes, SignatureArgument.lifetime, right]
    · simpa [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
        Signature.slots, SignatureArgument.contents, argumentContext, tag] using
        (ExtractInputs.cons (.perm (.refl _)) .nil : ExtractInputs _
          [(.var "rightArg", .whole (.unique right (.sum [.unit])))] _)
    · unfold useInstantiatedResult
      apply Body.unpackUnique (κ := right) (ty := tag) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.caseUnique (κ := right) (variants := [.unit]) _
        (.var (by decide)) rightLive (.perm (.refl _)) rfl
      intro i payload e lookup arm
      cases i with
      | zero =>
        cases Option.some.inj arm
        apply Body.releaseUnique (κ := right) (.perm (.refl _))
        apply Body.endLifetime
        simp [unblockContext, Slot.unblock, rightBlocked, leftInput, leftBlocked, fn, distinctKeys]
        apply Body.delete (ty := .initialized tag) (by decide) (.perm (.refl _))
        apply Body.letCall (declared := by simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, call_outlives_nil])
          (rest := [leftBlocked, fn])
          lifetimeRoundTrip #v[left] #v["leftArg"] (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        · intro κ member
          have found : κ = left ∨ κ = parent := by simpa using member
          rcases found with rfl | rfl
          · exact .fromParents List.mem_cons_self (by simp)
          · exact .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
        · simp [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
            Signature.borrowLifetimes, SignatureArgument.lifetime]
        · simpa [lifetimeRoundTrip, SignatureScheme.instantiate, SignatureArgument.mapLifetime, LifetimeRef.resolve,
            Signature.slots, SignatureArgument.contents, argumentContext, tag, leftBlocked, fn] using
            (ExtractInputs.cons (.perm (.refl _)) .nil : ExtractInputs _
              [(.var "leftArg", .whole (.unique left (.sum [.unit])))] _)
        · apply Body.unpackUnique (κ := left) (ty := tag) (by decide) (by decide) (.perm (.refl _))
          apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
          apply Body.caseUnique (κ := left) (variants := [.unit]) _
            (.var (by decide)) (.fromParents List.mem_cons_self (by simp)) (.perm (.refl _)) rfl
          intro j payload branch lookup arm
          cases j with
          | zero =>
            cases Option.some.inj arm
            apply Body.releaseUnique (κ := left) (.perm (.refl _))
            apply Body.endLifetime
            simp [unblockContext, Slot.unblock, leftBlocked, fn]
            apply Body.delete (ty := .initialized tag) (by decide) (.perm (.refl _))
            apply Body.forgetFunction (p := .var "roundTrip") (scheme := lifetimeRoundTrip) (.perm (.refl _))
            apply Body.new (n := 0) (by decide)
            exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
          | succ j => simp at lookup
      | succ i => simp at lookup

theorem indexed_borrow_call_derived : MainDerivation "return" indexedBorrowCallBody := by
  intro parent
  unfold indexedBorrowCallBody
  apply Body.letFunction #v["selectedInput", "otherInput"] indexedBorrowScheme (by decide) (by decide) (by decide)
  · intro selected call
    change Vector Lft 2 at selected
    have otherLive : CallLifetime [(call, [])] selected[1] ((indexedBorrowScheme.instantiate selected).external call) :=
      .fromExternal (κ := call)
        (by simp [indexedBorrowScheme, indexedBorrowSignature, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
          LifetimeRef.resolve, Signature.external, SignatureArgument.lifetime])
        (.fromParents List.mem_cons_self (by simp))
    simp [indexedBorrowScheme, indexedBorrowSignature, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
      LifetimeRef.resolve, Signature.slots, SignatureArgument.contents, argumentContext] at otherLive ⊢
    unfold indexedBorrowFunctionBody useInstantiatedResult
    apply Body.unpackUnique (κ := selected[1]) (ty := .sum [.unit]) (by decide) (by decide) (.perm (.swap _ _ _))
    apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
    apply Body.caseUnique (κ := selected[1]) (variants := [.unit])
      [.app (.var "calleeReturn") [.var "selectedInput"]]
      (.var (by decide)) otherLive (.perm (.refl _)) rfl
    intro i payload e lookup arm
    cases i with
    | zero =>
      cases Option.some.inj arm
      apply Body.releaseUnique (κ := selected[1]) (.perm (.refl _))
      exact Body.returnBox (by decide) (by decide) (.perm (.refl _))
    | succ i => simp at lookup
  · apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
    apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit]) (tag := 0) (by decide) rfl (.refl _)
    apply Body.newLifetime []
    intro left
    let tag : Layout := .sum [.unit]
    let fn : CPS.Expr × Slot := (.var "selectFirst", .function indexedBorrowScheme)
    let leftBlocked : CPS.Expr × Slot := (.var "leftOwner", .blockedBox left tag)
    let leftInput : CPS.Expr × Slot := (.var "leftArg", .whole (.unique left tag))
    apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := left) (ty := tag) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "leftArg", .whole (.uninit 1)),
        (.var "rightOwner", .whole (.initialized tag))]) (l₂ := [fn])))
    apply Body.packUnique (κ := left) (ty := tag) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    apply Body.newLifetimeWithAtom [left]
    intro atom
    let right := lifetimeWithParents [left] atom
    have distinctKeys : intersectionKey left ≠ intersectionKey right := by
      intro equal
      apply caller_instantiations_distinct left atom
      simpa only [intersectionKey_spec] using congrArg ListPerm.ofList equal
    let rightBlocked : CPS.Expr × Slot := (.var "rightOwner", .blockedBox right tag)
    let rightInput : CPS.Expr × Slot := (.var "rightArg", .whole (.unique right tag))
    apply Body.new (n := 1) (by decide)
    apply Body.borrowBox (κ := right) (ty := tag) (.var (by decide))
      (.perm (List.perm_middle (l₁ := [(.var "rightArg", .whole (.uninit 1)), leftInput, leftBlocked]) (l₂ := [fn])))
    apply Body.packUnique (κ := right) (ty := tag) (by decide) (by decide)
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
    have leftLive : CallLifetime [(right, [left]), (left, []), (parent, [])] left :=
      .fromParents (List.mem_cons_of_mem _ List.mem_cons_self) (by simp)
    have rightLive : CallLifetime [(right, [left]), (left, []), (parent, [])] right :=
      .fromParents List.mem_cons_self (by simpa using leftLive)
    apply Body.letCall (declared := by
      simp [indexedBorrowScheme, indexedBorrowSignature, SignatureScheme.instantiate,
        SignatureArgument.mapLifetime, call_outlives_nil]) (rest := [rightBlocked, leftBlocked, fn])
      indexedBorrowScheme #v[left, right] #v["leftArg", "rightArg"]
      (by decide) (by decide) (by decide) (by simp) (by simp) (by simp [fn])
    · intro κ member
      have found : κ = right ∨ κ = left ∨ κ = parent := by simpa using member
      rcases found with rfl | rfl | rfl
      · exact rightLive
      · exact leftLive
      · exact .fromParents (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by simp)
    · simp [indexedBorrowScheme, indexedBorrowSignature, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
        LifetimeRef.resolve, Signature.borrowLifetimes, SignatureArgument.lifetime, right]
    · have take : ExtractInputs [rightInput, rightBlocked, leftInput, leftBlocked, fn]
          [leftInput, rightInput] [rightBlocked, leftBlocked, fn] :=
        .cons (.perm (List.perm_middle (l₁ := [rightInput, rightBlocked]) (l₂ := [leftBlocked, fn])))
          (.cons (.perm (.refl _)) .nil)
      simpa [indexedBorrowScheme, indexedBorrowSignature, SignatureScheme.instantiate, SignatureArgument.mapLifetime,
        LifetimeRef.resolve, Signature.slots, SignatureArgument.contents, argumentContext,
        leftInput, rightInput, tag] using take
    · unfold useInstantiatedResult
      apply Body.unpackUnique (κ := left) (ty := tag) (by decide) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.caseUnique (κ := left) (variants := [.unit]) _
        (.var (by decide)) leftLive (.perm (.refl _)) rfl
      intro i payload e lookup arm
      cases i with
      | zero =>
        cases Option.some.inj arm
        apply Body.releaseUnique (κ := left) (.perm (.refl _))
        apply Body.endLifetime
        simp [unblockContext, Slot.unblock, rightBlocked, leftBlocked, fn, distinctKeys]
        apply Body.delete (ty := .initialized tag) (by decide) (.perm (.refl _))
        apply Body.endLifetime
        simp [unblockContext, Slot.unblock]
        apply Body.delete (ty := .initialized tag) (by decide) (.perm (.refl _))
        apply Body.forgetFunction (p := .var "selectFirst") (scheme := indexedBorrowScheme) (.perm (.refl _))
        apply Body.new (n := 0) (by decide)
        exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
      | succ i => simp at lookup

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation
