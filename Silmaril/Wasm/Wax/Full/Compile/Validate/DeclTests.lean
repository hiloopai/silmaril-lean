module

import Silmaril.Wasm.Wax.Full.Compile.Validate.Decl.Thms
import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Link.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Validate.SubLaws.Defs
import Silmaril.Wasm.Wax.Full.Compile.Validate.Link.Thms
meta import Silmaril.Wasm.Wax.Full.Compile.Binary.ModuleTests

/-! # Fixtures for the declarative judgement and well-formed type environments

* **Declarative typing by computation.** `checkSeq_iff` turns a run of the checker into a
  `SeqT` derivation (the `example`s), and a rejection into the absence of any derivation
  with that result.
* **Well-formedness.** `checkWf` holds on the reference module and on modules with
  equivalent recursion groups, and fails on a forward supertype.

The metadata fixtures are in `MetadataTests`.
-/

namespace Silmaril.Wasm.Wax.Full.Validate.DeclTests

open Target

theorem default_sub_refl (C : Ctx) (h : C.sub = fun a b => a == b) (t : BValType) :
    C.sub t t = true := by
  simp [h]

/-- Locals `[i64 i64 i64 i64]`, default (syntactic) subtyping. -/
def wideCtx : Ctx := { locals := #[.i64, .i64, .i64, .i64] }

def wideSeq : List BInstr :=
  [.localGet 0, .localGet 1, .localGet 2, .localGet 3, .add128, .mulWide .signed, .drop]

/-- A wide-arithmetic sequence, typed declaratively by running the checker. -/
example : SeqT wideCtx #[true, true, true, true] wideSeq [] [.i64] #[true, true, true, true] :=
  (checkSeq_iff (default_sub_refl wideCtx rfl) (by decide)).mp rfl

/-- `br_if` and `local.tee` inside a label, from a non-empty stack: the frame is kept. -/
def brCtx : Ctx := { locals := #[.i32], labels := [[.i64]] }

example : SeqT brCtx #[false] [.const (.i64 7), .const (.i32 1), .localTee 0, .brIf 0]
    [.f32] [.f32, .i64] #[true] :=
  (checkSeq_iff (default_sub_refl brCtx rfl) (by decide)).mp rfl

/-- A rejected sequence has no declarative type with any result. -/
example (ys : List BValType) (ι' : Init) :
    ¬ SeqT wideCtx #[true, true, true, true] [.localGet 0, .add128] [] ys ι' := by
  rw [← checkSeq_iff (default_sub_refl wideCtx rfl) (by decide)]
  intro h; cases h

/-! ## `try_table` and `br_table` -/

/-- One label `[i32]`, tag 0 of type `[i32] → []`. -/
def tryCtx : Ctx :=
  { types := #[{ typ := .func ⟨#[(none, .i32)], #[]⟩, supertype := none, final := true }],
    tags := #[0], labels := [[.i32]] }

/-- A `try_table` whose `catch` delivers the tag's `i32` to the outer label is typed in
`SeqT` (reachable, structured) by running the checker. -/
example : ∃ ys ι', SeqT tryCtx #[] [.tryTable () none [.catch 0 0] [.nop]] [] ys ι' :=
  (checkSeq_ok_iff ⟨fun _ => by simp [tryCtx], fun a b c h₁ h₂ => by simp_all [tryCtx],
    fun r s h => by simp_all [tryCtx], fun u r h => by simp_all [tryCtx],
    fun u t _ h => by simp_all [tryCtx]⟩ (by decide)).mp ⟨_, rfl⟩

/-- A `br_table` whose labels have different types is still typed with the bottom types
when its operand is `bot`: after `unreachable`, the checker accepts it, so `SeqOkB`
holds. -/
def tableCtx : Ctx := { tryCtx with labels := [[.i32], [.f32]] }

example : SeqOkB tableCtx #[] [.unreachable, .brTable [0] 1] [] [] #[] :=
  checkSeq_finish_sound (C := tableCtx) (is := [.unreachable, .brTable [0] 1]) (xs := [])
    (ι := #[]) (rs := []) (s' := { stk := [], unr := true, init := #[] }) (by decide) rfl rfl

/-- Legacy `try` with a `catch` (starting from the tag's `i32`) and a `catch_all`, typed
with the bottom-type judgement from the checker's acceptance. -/
def tryLegacy : List BInstr :=
  [.try () (some (.valType .i32)) [.const (.i32 1)] [(0, [])] (some [.const (.i32 2)])]

example : SeqOkB tryCtx #[] tryLegacy [] [.i32] #[] :=
  checkSeq_finish_sound (C := tryCtx) (is := tryLegacy) (xs := []) (ι := #[]) (rs := [.i32])
    (s' := { stk := [.val .i32], init := #[] }) (by decide) rfl rfl

/-- `br_on_non_null` on a bottom operand, to a label `[(ref func)]`: typed with the bottom
types from the checker's acceptance. -/
def nonNullCtx : Ctx := { labels := [[.ref ⟨false, .func⟩]] }

example : SeqOkB nonNullCtx #[] [.unreachable, .brOnNonNull 0] [] [] #[] :=
  checkSeq_finish_sound (C := nonNullCtx) (is := [.unreachable, .brOnNonNull 0]) (xs := [])
    (ι := #[]) (rs := []) (s' := { stk := [], unr := true, init := #[] }) (by decide) rfl rfl

/-! ## Well-formed type environments -/

meta section

-- The reference module's types are well formed, so its context satisfies `SubLaws`.
#guard (TypeEnv.ofGroups Binary.ModuleTests.payload.types).checkWf

def pt : BRecType :=
  #[(none, { typ := .struct #[(none, ⟨false, .value .i32⟩)], supertype := none, final := false })]
def sub (s : Nat) : BRecType :=
  #[(none, { typ := .struct #[(none, ⟨false, .value .i32⟩), (none, ⟨false, .value .i64⟩)],
             supertype := some s, final := true })]

-- Two equivalent groups, each with a subtype: coherent.
#guard (TypeEnv.ofGroups [pt, pt, sub 0, sub 1]).checkWf
-- A supertype declared later is not well formed.
#guard !(TypeEnv.ofGroups [sub 1, pt]).checkWf
-- Subtyping through an equivalent supertype, and transitively.
#guard (TypeEnv.ofGroups [pt, pt, sub 0]).defSub 2 1

end

end Silmaril.Wasm.Wax.Full.Validate.DeclTests
