module

public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Dialect.Thms
public import Silmaril.Machine.MemInterface.V2.Sail.Alloc.Institution.Defs

/-! # Executable allocation and typed region examples -/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks

def plan : Choice := { layout := ⟨16, 8⟩ }
def first : Ref := { base := 16, generation := 0 }
def second : Ref := { first with generation := 1 }

def allocated := run .sqlite empty plan (.malloc 3)
def written := (access .ub allocated.2 0 (.store (some (first.advance 6)) 91)).2
def moved := run .sqlite written { layout := ⟨32, 16⟩ } (.realloc64 (some first) 10)
def shrunk := run .sqlite written plan (.realloc (some first) 4)
def freed := (release written (some first)).2
def reused := run .sqlite freed plan (.malloc64 8)

-- A byte beyond the request but inside the usable allocation survives growth.
example : allocated.1 = .ok (some first) := rfl
example : (run .sqlite written {} (.msize (some first))).1 = .ok 8 := rfl
example : moved.2.bytes 38 = some 91 ∧ moved.2.bytes 40 = none := ⟨rfl, rfl⟩
example : moved.2.bytes 22 = none := rfl
example : shrunk.1 = .ok (some second) ∧ shrunk.2.bytes 22 = none := ⟨rfl, rfl⟩
example : (release shrunk.2 (some first)).1 = .error (.ub .stale) := rfl
example : (run .sqlite written {} (.realloc (some first) 9)).2 = written := rfl

-- NULL, signed sizes, wide requests and pinned limits.
example : release written none = (.ok (), written) := rfl
example : (run .sqlite written {} (.msize none)).1 = .ok 0 := rfl
example : (run .sqlite written plan (.realloc (some first) (-1))).2 = freed := rfl
example : (run .sqlite empty plan (.malloc 0x80000000)).1 = .ok none := rfl
example : (run .sqlite empty { layout := ⟨8, 2^32⟩ } (.malloc64 4294967296)).1 =
    .ok (some { base := 8, generation := 0 }) := rfl
example : (run .pinned written { layout := ⟨8, 2^32⟩ }
    (.realloc64 (some first) 4294967296)) = (.ok none, written) := rfl
example : (run .sqlite empty { layout := ⟨4, 8⟩ } (.malloc 1)).1 = .ok none := rfl
example : (run .aligned4 empty { layout := ⟨4, 8⟩ } (.malloc 1)).1 =
    .ok (some { base := 4, generation := 0 }) := rfl
example : (run .sqlite empty { layout := ⟨2^64-8, 9⟩ } (.malloc 8)).1 = .ok none := rfl
example : (run .sqlite written { layout := ⟨8, 9⟩ } (.malloc 1)).1 = .ok none := rfl

-- Address reuse, invalid aliases, permissions and span boundaries.
example : reused.1 = .ok (some second) ∧ reused.2.bytes 22 = none := ⟨rfl, rfl⟩
example : (release freed (some first)).1 = .error (.ub .stale) := rfl
example : (access .unspecified reused.2 0 (.load (some first))).1 = .error (.ub .stale) := rfl
example : (access .ub freed 0 (.store (some first) 1)).1 = .error (.ub .stale) := rfl
example : (run .sqlite freed {} (.msize (some first))).1 = .error (.ub .stale) := rfl
example : (run .sqlite written {} (.msize (some (first.advance 1)))).1 =
    .error (.ub .interior) := rfl
example : (release written (some first.borrow)).1 = .error (.ub .permission) := rfl
example : (access .ub written 0 (.store (some first.borrow) 1)).1 = .error (.ub .permission) := rfl
example : (access .ub written 0 (.load (some (first.borrow.advance 6)))).1 = .ok 91 := rfl
example : written.check (first.advance 7) .read 2 = .error (.ub .bounds) := rfl
example : (access .ub written 0 (.load none)).1 = .error (.ub .null) := rfl

-- The three policies really differ on the same allocation.
def report (mode : SizeRule) :=
  (run { Policy.sqlite with sizeRule := mode } written { rule := mode } (.msize (some first))).1

example : report .exact = .ok 8 ∧ report .guaranteed = .ok 3 ∧ report .weak = .ok 0 :=
  ⟨rfl, rfl, rfl⟩

example (b : BitVec 8) : access .unspecified written b (.load (some first)) = (.ok b, written) :=
  rfl
example : (access .ub written 0 (.load (some first))).1 = .error (.ub .unwritten) := rfl
example : calloc .sqlite empty plan (0x8000000000000000, 2) = (.error .overflow, empty) := rfl
example : (calloc .sqlite empty plan (2, 3)).2.bytes 21 = some 0 := rfl
example : (calloc .sqlite empty plan (2, 3)).2.bytes 22 = none := rfl
example : calloc .sqlite empty plan (0, 3) = (.ok none, empty) := rfl

-- A competing issuer receives no allocation reply.
def held : Locked Bool := ((written.bytes, ⟨fun _ => some true, ()⟩), written.table)

example (op : Op) (r : api.Reply op) (e : Event Bool) (u : Locked Bool) :
    ¬ (lockedSC .sqlite 0 (fun _ _ => first)).extra false op r e held u := by
  intro h
  have := (locked_preserves h).1
  cases this

example : authorized 0 true held first .write 16 8 :=
  ⟨rfl, rfl, ⟨plan.layout, 3, 0⟩, rfl⟩

open Dialect

-- A typed region checks for NULL, stores, loads through a borrowed alias,
-- frees the original and returns the saved byte. Failure returns the input.
def roundTrip : Region [.base .i32, .base .byte] (.base .byte) :=
  .op .malloc (.var .z) <|
  .case (SSA.Tm.pop (S := sig) PureOp.isNull (.var .z))
    (.app .stoup (.var (.s (.s (.s .z)))))
    (.op .store (.pair (.var (.s .z)) (.var (.s (.s (.s .z))))) <|
     .op .load (SSA.Tm.pop (S := sig) PureOp.borrow (.var (.s (.s .z)))) <|
     .op .free (.var (.s (.s (.s .z)))) <|
     .app .stoup (.var (.s .z)))

def demo (d : Choice) : Exit (BitVec 8) × Table :=
  let out := execute .sqlite (fun _ _ => d) roundTrip (3#32, 42#8, ()) empty
  (out.1, out.2.table)

def useAfterFree : Region [.base .ptr] (.base .byte) :=
  .op .free (.var .z) <| .op .load (.var (.s .z)) <| .app .stoup (.var .z)

def staleDemo : Exit (BitVec 8) :=
  (execute .sqlite (fun _ _ => plan) useAfterFree (some first, ()) written).1

example : Prim.malloc.src ≠ Prim.malloc64.src := by intro h; cases h
example : demo plan = (.done 42, ⟨[], 1⟩) := by decide +kernel
example : demo {} = (.done 42, ⟨[], 0⟩) := by decide +kernel
example : staleDemo = .fault (.ub .stale) := by decide +kernel

end Silmaril.Machine.MemInterface.V2.Sail.Alloc.Checks
