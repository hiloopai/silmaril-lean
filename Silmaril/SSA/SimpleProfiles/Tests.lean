module

import Silmaril.SSA.SimpleProfiles.Thms

/-! # Boundary cases for the SQLite SSA profiles -/

namespace Silmaril.SSA.SimpleProfiles.Tests

open SQLite.CallsABI hiding pthreadMutexEnter

/-! Modular results; the syntax does not admit overflow flags. -/

private def wrapped : Body scalar .pure ⟨[], some .i8⟩ where
  term := binary (t := .i8) (by decide) .addi (literal .i8 255#8) (literal .i8 1#8)
  finite := by simp [acyclic, binary, literal]

example : (wrapped.tree ()).value = 0#8 := rfl

/-! Byte bounds, overlap and lazy branches. -/

private def zeroed : Heap := fun _ => 0
private def rw8 : Grants := ⟨[⟨32, 8⟩], [⟨32, 8⟩]⟩

example : Allowed rw8.reads .i32 32#64 4 := by decide +kernel
example : ¬ Allowed rw8.reads .i32 32#64 5 := by decide +kernel
example : ¬ Allowed rw8.reads .i32 0#64 32 := by decide +kernel
example : ¬ Allowed [⟨0, 2^65⟩] .i32 0xffffffffffffffff#64 1 := by decide +kernel

example : ((lengthBody.tree (0#64, ())).runMem ⟨[], []⟩ zeroed).map Prod.fst = some 0#32 :=
  rfl

example : ((lengthBody.tree (8#64, ())).runMem ⟨[], []⟩ zeroed).isSome = false :=
  by decide +kernel

example : ((lengthBody.tree (8#64, ())).runMem rw8 (store zeroed .i32 32 42#32)).map
    Prod.fst = some 42#32 := rfl

-- Distinct pointer bases can still denote the same scalar.
example : (forward? rw8 .i32 32#64 34#64 2 0 5#32 Tree.done).isSome = true := by decide +kernel
example : (forward? ⟨[], rw8.writes⟩ .i32 32#64 32#64 0 0 5#32 Tree.done).isSome = false :=
  by decide +kernel

-- Adjacent ranges are disjoint, overlapping ranges are not.
example : (hoist? rw8 .i32 .i32 32#64 36#64 0 0 5#32 Tree.done).isSome = true :=
  by decide +kernel

example : (hoist? rw8 .i16 .i8 32#64 33#64 0 0 0xabcd#16 Tree.done).isSome = false :=
  by decide +kernel

-- A counterexample to the unguarded rewrite, with both grants present.
example : (((writeField .i16 32#64 0 0xabcd#16).bind fun _ =>
    readField .i8 33#64 0).runMem rw8 zeroed).map Prod.fst = some 0xab#8 := rfl

example : (((readField .i8 33#64 0).bind fun old =>
    (writeField .i16 32#64 0 0xabcd#16).bind fun _ =>
      Tree.done old).runMem rw8 zeroed).map Prod.fst = some 0#8 := rfl

-- Partial overlap is permitted in the byte model. Copy the old eight bytes.
private def fileGrants : Grants := ⟨[⟨32, 8⟩], [⟨33, 8⟩]⟩

example : ((fileSizeBody.tree (8#64, 33#64, ())).runMem fileGrants
    (store zeroed .i64 32 0x0102030405060708#64)).map (fun (_, h) => h 40) = some 1 :=
  by decide +kernel

/-! A synthetic handler makes discarded results and transitive effects observable.
This is a regression oracle, not a pthread specification. -/

private def counter : Model Nat Nat := fun _ =>
  ⟨fun _ w => w > 0, fun _ w tr _ w' => tr = [w] ∧ w' = w + 1⟩

private theorem counted (p : BitVec 64) (w : Nat) (pos : w > 0) :
    (pthreadMutexEnter p).runCalls counter w [w] () (w + 1) :=
  (enter_effects ..).mpr ⟨13#32, pos, rfl, rfl⟩

example (p : BitVec 64) : ¬((pthreadMutexEnter p).runCalls counter).returns 0 := by
  rintro ⟨tr, ⟨⟩, w, h⟩
  obtain ⟨_, pre, _⟩ := (enter_effects ..).mp h
  exact Nat.lt_irrefl 0 pre

example (p : BitVec 64) : (pthreadMutexEnter p).runCalls counter ≠ Rel.ret () := by
  intro eq
  have h := eq ▸ counted p 1 (by decide)
  exact List.cons_ne_nil _ _ h.1

example (p q : BitVec 64) :
    ((pthreadMutexEnter p).bind fun _ => pthreadMutexEnter q).runCalls counter 1 [1, 2] () 3 := by
  rw [runCalls_bind]
  exact ⟨[1], 2, (), [2], counted p 1 (by decide), counted q 2 (by decide), rfl⟩

end Silmaril.SSA.SimpleProfiles.Tests
