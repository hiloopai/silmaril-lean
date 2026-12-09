module

public import Silmaril.Machine.BPF.Linux.Thms

/-! Handwritten byte strings and kernel-checked interpreter observations. -/

@[expose] public section
namespace Silmaril.Machine.BPF.Linux.Tests
open ISA (Byte Size)
open Extended (Word State RunResult Stop noCalls)

def start : State Unit := Extended.initial { shared := () } 0x11223344fedcba98

def platform : Platform := { arena := some { userHi := 0x7f12 } }

def observe (r : Outcome Unit (RunResult Unit)) : Sum Reject (Option Stop) :=
  match r.result with
  | .error (why, _) => .inl why
  | .ok t => .inr t.reason?

def test (p : List Concrete) (n : Nat) (b : Budget := {}) (plat : Platform := platform)
    (cfg : Extended.Config := {}) (s : State Unit := start) : Outcome Unit (RunResult Unit) :=
  run cfg plat p noCalls n s b

/-- Word on stack, may_goto over a two-slot literal, then arena to user. -/
def little : List Byte := [
  0xc3, 0x1a, 0xf8, 0xff, 0x10, 1, 0, 0,
  0xc3, 0xa0, 0xf8, 0xff, 0, 1, 0, 0,
  0xe5, 0, 2, 0, 0, 0, 0, 0,
  0x18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0,
  0xbf, 0, 1, 0, 0, 0, 1, 0,
  0x95, 0, 0, 0, 0, 0, 0, 0]

def mixed : List Concrete := [
  .extra (.release .w 10 1 (-8)), .extra (.acquire .w 0 10 (-8)), .extra (.mayGoto 2),
  .base (.core (.wide 0 (.literal 0x100000000))), .extra (.cast .toUser 0 0), .base (.core .exit)]

theorem little_wire : fromBytes .little .all little = some mixed ∧
    ISA.Extended.fromBytes .little .rfc9669 .all little = none := by decide +kernel

theorem mixed_run :
    observe (runBytes {} platform .all little noCalls 5 start ⟨0, []⟩) =
      .inr (some (.exit 0x7f12fedcba98)) ∧
    observe (test mixed 6) = .inr (some (.exit 0)) := by decide +kernel

theorem big_wire : fromBytes .big .all [
    0xcb, 0xa1, 0xff, 0xfe, 0, 0, 1, 0x10,
    0xd3, 0x2a, 0xff, 0xfe, 0, 0, 1, 0,
    0xdb, 0x3a, 0xff, 0xf8, 0, 0, 1, 0,
    0xbf, 0x43, 0, 1, 0, 0, 0, 1,
    0xe5, 0, 0xff, 0xfd, 0, 0, 0, 0] = some [
      .extra (.release .h 10 1 (-2)), .extra (.acquire .b 2 10 (-2)),
      .extra (.acquire .dw 3 10 (-8)), .extra (.cast .toArena 4 3),
      .extra (.mayGoto (-3))] := by decide +kernel

def badSlots : List ISA.Extended.Raw := [
  ⟨0xe5, 0, 1, 0, 0⟩, ⟨0xe5, 1, 0, 0, 0⟩, ⟨0xe5, 0, 0, 0, 1⟩, ⟨0xe6, 0, 0, 1, 0⟩,
  ⟨0xbc, 0, 1, 1, 1⟩, ⟨0xbf, 0, 1, 0, 1⟩, ⟨0xbf, 0, 1, 1, 0x10001⟩,
  ⟨0xc3, 11, 1, 0, 0x100⟩, ⟨0xdb, 2, 1, 0, 0x111⟩, ⟨0xd3, 1, 2, 0, 0⟩]

theorem malformed :
    badSlots.all (fun r => (decode .all [r]).isNone) ∧
    decodeProgram .all [⟨0x18, 0, 0, 0, 0⟩, ⟨0xe5, 0, 0, 0, 0⟩] = none ∧
    fromBytes .little .all (little ++ [0]) = none ∧
    observe (runBytes {} platform .disabled little noCalls 0 start {}) = .inl .encoding :=
  by decide +kernel

def access (store load : Size) : List Concrete := [
  .extra (.release store 10 1 (-8)), .extra (.acquire load 0 10 (-8)), .base (.core .exit)]

theorem widths :
    observe (test (access .b .b) 3) = .inr (some (.exit 0x98)) ∧
    observe (test (access .h .h) 3) = .inr (some (.exit 0xba98)) ∧
    observe (test (access .w .w) 3) = .inr (some (.exit 0xfedcba98)) ∧
    observe (test (access .dw .dw) 3) = .inr (some (.exit 0x11223344fedcba98)) ∧
    observe (test (access .h .b) 3 (cfg := { host := .big })) = .inr (some (.exit 0xba)) :=
  by decide +kernel

def ro : State Unit := Extended.initial { shared := (), memory := fun _ => .ro 0xff }

theorem permissions :
    observe (test [.extra (.acquire .b 0 1 0), .base (.core .exit)] 2 (s := ro)) =
      .inr (some (.exit 255)) ∧
    observe (test [.extra (.release .b 1 1 0)] 1 (s := ro)) =
      .inr (some (.fault (.ub .unwritable))) ∧
    observe (test [.extra (.acquire .w 0 10 (-3))] 1) = .inr (some (.fault (.ub .misaligned))) ∧
    observe (test [.extra (.acquire .dw 0 10 (-8))] 1) = .inr (some (.fault (.ub .unreadable))) ∧
    observe (test [.extra (.cast .toArena 10 1)] 1) = .inr (some (.fault (.rejected (.register 10)))) :=
  by decide +kernel

theorem platform_rejections :
    observe (test (access .dw .dw) 1 (plat := { long64 := false })) = .inl .needsLong64 ∧
    observe (test [.extra (.acquire .dw 0 1 0)] 1 (plat := { long64 := false })) = .inl .needsLong64 ∧
    observe (test [.extra (.cast .toUser 0 1)] 1 (plat := {})) = .inl .missingArena := by decide +kernel

/-- First page from the x86-64 example in Linux v6.18 kernel/bpf/arena.c. -/
theorem arena_page :
    Arena.cast ⟨0x7f7d, false⟩ .toArena 0x7f7d26200000 = 0x26200000 ∧
    Arena.cast ⟨0x7f7d, false⟩ .toUser 0x26200000 = 0x7f7d26200000 := by decide +kernel

theorem casts :
    Arena.cast ⟨0x7f12, false⟩ .toArena 0x7f12fedcba98 = 0xfedcba98 ∧
    Arena.cast ⟨0x7f12, true⟩ .toUser 0x1234fedcba98 = 0xfedcba98 ∧
    Arena.cast ⟨0x7f12, false⟩ .toUser 0x100000000 = 0 := by decide +kernel

def loop : List Concrete := [
  .base (.core (.alu .w64 .mov 0 (.imm 0))), .extra (.mayGoto 2),
  .base (.core (.alu .w64 .add 0 (.imm 1))), .base (.core (.ja (-3))), .base (.core .exit)]

theorem counter_and_fuel :
    observe (test loop 8 ⟨2, []⟩) = .inr none ∧
    (test loop 8 ⟨2, []⟩).budget = ⟨0, []⟩ ∧
    observe (test loop 9 ⟨2, []⟩) = .inr (some (.exit 2)) ∧
    branch 4 (-3) ⟨0, []⟩ = (2, ⟨0, []⟩) ∧
    branch 4 0 ⟨2, []⟩ = (5, ⟨2, []⟩) ∧
    observe (test [.extra (.mayGoto 1), .base (.core (.wide 0 (.literal 4)))] 2 ⟨0, []⟩) =
      .inr (some (.fault (.ub .badPC))) := by decide +kernel

/-- The callee falls through with a fresh counter. The caller resumes at zero. -/
def nested : List Concrete := [
  .base (.core (.localCall 3)), .extra (.mayGoto 1), .base (.core (.neg .w64 0)), .base (.core .exit),
  .extra (.mayGoto 1), .base (.core (.alu .w64 .mov 0 (.imm 7))), .base (.core .exit)]

theorem frame_budgets :
    (test nested 2 ⟨0, []⟩).budget = ⟨8388607, [0]⟩ ∧
    (test nested 6 ⟨0, []⟩).budget = ⟨0, []⟩ ∧
    observe (test nested 6 ⟨0, []⟩) = .inr (some (.exit 7)) := by decide +kernel

end Silmaril.Machine.BPF.Linux.Tests
