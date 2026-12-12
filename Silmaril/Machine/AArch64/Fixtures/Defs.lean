module

public import Silmaril.Machine.AArch64.Step.Defs
public import Silmaril.Machine.AArch64.Memory.Image.Defs
public import Silmaril.Machine.Execution

/-!
# AArch64 fixtures: a compiled function, from its entry to its RET

A fixture is the list of instruction words of one compiled function, as pinned in
`tools/aarch64-difftest/fixtures/pinned/words.txt`. This module puts such a list in a
memory, says what it means that the function runs from its entry to its return, and gives
three fixtures, `sat_add_u32`, `clamp_i32` and `strlen`. The statements are in
`Silmaril.Machine.AArch64.Fixtures.Thms`.

## What is here

* `Fixture`: a name, the words, and where the words come from.
* `Fixture.codeRegion`, `Fixture.regions`, `Fixture.image`, `Fixture.memory`: the memory
  that holds the words at a base address, as an image
  (`Silmaril.Machine.AArch64.Memory.Image.Defs`), so that the kernel can check facts about
  it. Data regions and their bytes can be given beside the code.
* `Fixture.Covers`: an address is the address of a byte of the code.
* `Fixture.Returns`: the function runs from its entry to its return. See the next section.
* `satAddU32`: the three words of `sat_add_u32`. `satAddU32Spec`: its C source, written on
  32-bit vectors.
* `SatAddU32.base`, `SatAddU32.returnAddress`, `SatAddU32.memory`, `SatAddU32.entry`: the
  code address, the return address, the memory and the register state of the examples.
  `SatAddU32.final`: the register state at return, as a function of the state at entry.
  `SatAddU32.Observed`, `SatAddU32.observe`: what the concrete examples of `sat_add_u32`
  and of `clamp_i32` compare.
* `clampI32`: the seven words of `clamp_i32`. `clampI32Spec`: its C source, written on
  32-bit vectors with signed comparisons.
* `ClampI32.base`, `ClampI32.returnAddress`, `ClampI32.memory`, `ClampI32.entry`: the code
  address, the return address, the memory and the register state of the examples.
  `ClampI32.below`: the first comparison of the C source, `x < lo`, on the state at entry.
  `ClampI32.steps`: the number of instructions from entry to return, 4 or 5.
  `ClampI32.final`: the register state at return, as a function of the state at entry.
* `strlen`: the nine words of `strlen`. There is no C function written on vectors for it:
  the result is the number of bytes before the first zero byte, and the theorems state it
  with hypotheses on the bytes that the memory holds from the address in X0.
* `Strlen.base`, `Strlen.returnAddress`: the code address of the theorems and the return
  address of the examples. `Strlen.steps`: the number of instructions from entry to return
  for a string of `n` characters, 4 or `2 * n + 5`. `Strlen.final`: the register state at
  return, as a function of the state at entry and of `n`.
* `Strlen.dataRegion`, `Strlen.dataImage`, `Strlen.memory`, `Strlen.entry`: the data bytes,
  the memory and the register state of the examples. `Strlen.Observed`, `Strlen.observe`:
  what the concrete examples of `strlen` compare: X0, X1, X2, SP, the flags and the PC.
  This structure is separate from `SatAddU32.Observed`, which has X0, the flags and the PC.

## What "entry to RET" means

`f.Returns base n start final` says six things about a run of the machine
(`Silmaril.Machine.AArch64.Step.Defs`) that starts in `start`:

* `entered`: the PC of `start` is `base`, the address of the first word.
* `loaded`: the memory of `start` holds the fixture's words at `base`: for each `i`, a
  fetch at `base + 4 * i` gives word `i`.
* `ran`: `n` steps retire, one after the other, and the state after them is `final`. No
  step faults, traps or is `unsupported`.
* `inside`: before each of the `n` steps, the PC is the address of a byte of the fixture's
  code placed at `base`.
* `returned`: the PC of `final` is the value that X30 had in `start`.
* `outside`: that value is not the address of a byte of the code.

Together: the run starts at the first word, the first `n` program counters are in the code
and the next one is not. So the run leaves the code for the first time after exactly `n`
instructions, and it leaves it to the address that was in X30 at entry. "The X30
general-purpose register is used as the procedure call link register." (Arm ARM
DDI 0487 M.d, B1.2, p. B1-206.)

`outside` is a condition on the caller. If X30 held an address in the code, the PC after
the last instruction would again be in the code, and the run would not have left it.

What `Returns` does not say:

* It does not say that the last instruction is a RET. It says where the PC is after `n`
  instructions. That the third instruction of `sat_add_u32` is a RET is `satAddU32_decodes`
  of `Silmaril.Machine.AArch64.Fixtures.Thms`; that the fifth and the seventh instruction
  of `clamp_i32` are RETs is `clampI32_decodes`; that the seventh and the ninth instruction
  of `strlen` are RETs is `strlen_decodes`.
* It does not say which instructions ran. `clamp_i32` has two ways from its entry to a RET,
  of four and of five instructions, and `n` is the length of the one that was taken.
  `strlen` has a loop, and `n` grows with the string: `Strlen.steps`.
* `loaded` is about the memory of `start` only. No field says that the memory still holds
  the words before a later step. `SatAddU32.returns`, `ClampI32.returns` and
  `Strlen.returns` show more: the memory is the same in `start` and in `final`.
* It fits a leaf function only. A function that calls another one leaves its own code
  before it returns, and `inside` would be false.

## Where the arguments and the result are

That `a` is in W0, `b` in W1 and the result in W0 for `sat_add_u32`, and that `x` is in W0,
`lo` in W1, `hi` in W2 and the result in W0 for `clamp_i32`, and that the pointer `s` is
in X0 and the result in X0 for `strlen`, is not part of the Arm
architecture. It is the procedure call standard: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026). The rules are quoted at
`SatAddU32.entry`; `ClampI32.entry` applies them to three arguments, and `Strlen.entry` to
one pointer and a 64-bit result.
That standard is cited for the places of the arguments, of the result and of the return
address only, and nowhere for what an instruction does.

## Limits, and what is not claimed

* `Fixture.Returns` speaks of the memory only in `loaded`, for the state at entry. See
  "What `Returns` does not say" above.
* The code address of the theorems about the three fixtures is fixed: `SatAddU32.base`,
  `ClampI32.base` and `Strlen.base` are `0x1000`. Nothing is stated for another address.
* The memory of the theorems about `sat_add_u32` and `clamp_i32` is fixed: it holds the
  words and nothing else. The theorems about `strlen` are for any memory that holds the
  nine words at `0x1000`; `Strlen.memory` is the one memory of its examples.
* `satAddU32Spec` and `clampI32Spec` are the C sources transcribed by hand. No C semantics
  is modelled here, and no claim is made about the compiler. For `strlen` no C text is
  transcribed: `Strlen.final` has the number `n` in X0, and `Strlen.returns` of
  `Silmaril.Machine.AArch64.Fixtures.Thms` says under which hypotheses on the bytes in
  memory that `n` is the length of the string.
* The words written here were copied from the pinned listing by hand.
  `tools/aarch64-difftest/fixtures/build.sh --check-lean` compares them with the listing:
  for each function of the listing, the `words` of the fixture with that `name`, and that
  its `provenance` is the listing, the function and its object, and the compiler, the
  flags and the assembler of the listing's header. `make check` runs it when the AArch64
  modules are among its targets. It reads this file as text, in the form the three
  fixtures below are written in, and does not ask Lean for the value of a fixture.
  `build.sh --check` compares the listing with what the pinned compiler gives; it needs
  Docker and `make check` does not run it. Both are untrusted tooling.
* `Fixture.Covers` counts in natural numbers: for a `base` so high that the code would pass
  `2^64`, it names no wrapped address. No theorem here uses such a `base`.
* The limits of the step apply: Armv8.0, EL0, no exceptions, no interrupts
  (`Silmaril.Machine.AArch64.Step.Defs`).
-/

@[expose] public section

namespace Silmaril.Machine.AArch64

open Silmaril.Process (Memory Region)

/-! ## Fixtures -/

/-- The instruction words of one compiled function, with its name and provenance.

The words are those of `tools/aarch64-difftest/fixtures/pinned/words.txt`, in the order of
the listing: word `i` is the instruction at offset `4 * i` from the start of the function.
"A64 instructions have a fixed length of 32 bits and are always little-endian." (Arm ARM
DDI 0487 M.d, B2.9.2, p. B2-316.) -/
structure Fixture where
  /-- The name of the function in the pinned listing. -/
  name : String
  /-- The 32-bit instruction words, the one at the lowest address first. -/
  words : List (BitVec 32)
  /-- Where the words are pinned, and with which compiler and assembler. -/
  provenance : String

namespace Fixture

/-- The code: `4 * words.length` bytes at `base`, readable and executable, not writable.

The permissions are a choice of this model for a test memory. A fetch needs execute
permission only (`fetchWord` of `Silmaril.Machine.AArch64.Memory.Defs`). The code is
readable as well, so a load from an address in the code succeeds and gives a byte of an
instruction word. -/
def codeRegion (f : Fixture) (base : BitVec 64) : Region :=
  { base := base.toNat, size := 4 * f.words.length,
    permissions := { read := true, write := false, execute := true } }

/-- The regions of a memory that holds the fixture: the code region first, then the data
regions `data` as given. -/
def regions (f : Fixture) (base : BitVec 64) (data : List Region) : List Region :=
  f.codeRegion base :: data

/-- The bytes of a memory that holds the fixture: the bytes of the words at `base`, each
word least significant byte first (`wordsBytes`), in front of the data bytes `dataImage`.
The code block is first, so it hides data bytes at the same addresses. -/
def image (f : Fixture) (base : BitVec 64) (dataImage : Image) : Image :=
  (base.toNat, wordsBytes f.words) :: dataImage

/-- The memory that holds the fixture at `base`, with data regions and their bytes beside
the code; by default there are none. It is an `abbrev`, so that the rewriting step of the
recipe of `Silmaril.Machine.AArch64.Memory.Image.Thms` sees the image. -/
abbrev memory (f : Fixture) (base : BitVec 64) (data : List Region := [])
    (dataImage : Image := []) : Memory :=
  Image.memory (f.regions base data) (f.image base dataImage)

/-- `pc` is the address of a byte of the fixture's code placed at `base`. -/
def Covers (f : Fixture) (base pc : BitVec 64) : Prop :=
  base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 4 * f.words.length

instance (f : Fixture) (base pc : BitVec 64) : Decidable (f.Covers base pc) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Entered at `start`, at the first word of the fixture placed at `base`, the run leaves
the fixture's code after exactly `n` instructions, to the address X30 held at entry, in
`final`.

The six fields are explained in the module documentation, "What "entry to RET" means",
which also says what `Returns` does not say: that the last instruction is a RET, that the
memory holds the words after the first step, and anything about a function that calls
another. X30 is the link register (Arm ARM B1.2, p. B1-206). -/
structure Returns (f : Fixture) (base : BitVec 64) (n : Nat) (start final : MState) :
    Prop where
  /-- The run starts at the first word: the PC of `start` is `base`. -/
  entered : start.core.pc = base
  /-- The memory of `start` holds the fixture's words at `base`: word `i` is fetched at
  `base + 4 * i`. -/
  loaded : ∀ (i : Nat) (h : i < f.words.length),
    fetch start.memory (base + BitVec.ofNat 64 (4 * i)) = some f.words[i]
  /-- `n` instructions retire, one after the other, and give `final`. -/
  ran : Execution.run MState.stepOpt n start = some final
  /-- Before each of the `n` steps the PC is an address of the code placed at `base`. -/
  inside : Execution.SafePrefixes MState.stepOpt (fun m => f.Covers base m.core.pc) n start
  /-- Then the PC is the value X30 had at entry: the return address. -/
  returned : final.core.pc = start.core.readX .w64 30#5
  /-- The return address is not in the fixture's code, so the run has left it. -/
  outside : ¬ f.Covers base final.core.pc

end Fixture

/-! ## The fixture `sat_add_u32` -/

/-- The fixture `sat_add_u32`: `ADDS W0, W0, W1` (`2b010000`), `CSINV W0, W0, WZR, CC`
(`5a9f3000`), `RET` (`d65f03c0`).

Source: `tools/aarch64-difftest/fixtures/pinned/words.txt`, function `sat_add_u32` of
`arith.o`, offsets `0x00`, `0x04` and `0x08`. That listing was made with
`aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0`, flags
`-O2 -fno-tree-loop-distribute-patterns`, and
`GNU assembler (GNU Binutils for Debian) 2.44`, from
`examples/elf-ladder/01-leaf-arith/arith.c:34-37`. `satAddU32_decodes` of
`Silmaril.Machine.AArch64.Fixtures.Thms` gives the three decoded instructions. -/
def satAddU32 : Fixture where
  name := "sat_add_u32"
  words := [0x2b010000#32, 0x5a9f3000#32, 0xd65f03c0#32]
  provenance :=
    "tools/aarch64-difftest/fixtures/pinned/words.txt, sat_add_u32 (arith.o); " ++
    "compiler aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0, " ++
    "flags -O2 -fno-tree-loop-distribute-patterns; " ++
    "assembler GNU assembler (GNU Binutils for Debian) 2.44"

/-- The C function, on 32-bit vectors: `u32 s = a + b; return s < a ? 0xffffffffu : s;`.

Source: `examples/elf-ladder/01-leaf-arith/arith.c:34-37`, transcribed by hand. `+` on
`BitVec 32` is the sum modulo `2^32` and `<` compares the vectors as unsigned numbers. The
result is the sum if it fits in 32 bits, and `0xFFFFFFFF` if it does not: the sum wrapped
exactly when it is below `a`. As natural numbers this is `min (a + b) (2^32 - 1)`
(`satAddU32Spec_toNat` of `Silmaril.Machine.AArch64.Fixtures.Thms`). `u32` is
`unsigned int` (`examples/elf-ladder/common/rt.h:14`), and `int` is 32 bits in both data
models of the procedure call standard (release 2026Q3, "Scope": "LP64: SysV-like variant
where int is 32-bit", "LLP64: Windows-like variant where int and long int are 32-bit"). -/
def satAddU32Spec (a b : BitVec 32) : BitVec 32 := if a + b < a then 0xFFFFFFFF#32 else a + b

namespace SatAddU32

/-- The address of the code in the examples: `0x1000`. A choice of this model. -/
def base : BitVec 64 := 0x1000#64

/-- The return address of the examples: `0x4000`, the value of X30 in `entry`. A choice of
this model; it is not an address of the code (`0x1000` to `0x100B`). -/
def returnAddress : BitVec 64 := 0x4000#64

/-- The memory of the examples: the three words at `base`, in one region of 12 bytes that
is readable and executable, and nothing else. It is an `abbrev`, so that the rewriting step
of the recipe sees the image. -/
abbrev memory : Memory := satAddU32.memory base

/-- X0 = `x0`, X1 = `x1`, X30 = `returnAddress`, PC = `base`; every other register, SP and
the flags zero. `a` is W0 and `b` is W1 (AAPCS64 A.1, C.9); bits 63:32 of X0 and X1 are
unspecified at entry, so they are parameters here.

Source for the places of the arguments: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026), "Parameter passing rules".

* Rule A.1: "The Next General-purpose Register Number (NGRN) is set to zero."
* Rule C.9: "If the argument is an Integral or Pointer Type, the size of the argument is
  less than or equal to 8 bytes and the NGRN is less than 8, the argument is copied to the
  least significant bits in x[NGRN]. The NGRN is incremented by one."
* Stage C, introduction: "When an argument is assigned to a register any unused bits in the
  register have unspecified value."
* "Result return": "the result is returned in the same registers as would be used for such
  an argument."
* Table "General-purpose registers and AAPCS64 usage": r0…r7 are "Parameter/result
  registers", r30 is "LR", "The Link Register."

So the first argument `a`, a 32-bit unsigned integer, is the low 32 bits of X0, the second
argument `b` is the low 32 bits of X1, and the result is the low 32 bits of X0. The upper
halves of X0 and X1 can hold anything at entry, so `entry` takes all 64 bits of both. That
X30 holds the address to return to is the use of the link register; here it is
`returnAddress`.

The zeros in the other registers, in SP and in the flags are a choice for the examples. The
all-inputs theorem `SatAddU32.returns` does not use `entry`: it holds for every state whose
PC is `base` and whose X30 is not an address of the code. -/
def entry (x0 x1 : BitVec 64) : State :=
  ((({ regs := fun _ => 0#64, sp := 0#64, pc := base,
       nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5 x0).writeX .w64 1#5
    x1).writeX .w64 30#5 returnAddress

/-- The state at return, from the state `s` at entry: W0 written with `satAddU32Spec` of the
entry W0 and W1 (a 32-bit write), flags those of the ADDS, PC = entry X30.

The write is `X{32}(0) = …`, which clears bits 63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351).
The flags are those of `AddWithCarry{32}(W0, W1, '0')` (`adds_addsub_shift.xml:227-236`):
CSINV and RET write no flag. Every other register and SP are those of `s`. -/
def final (s : State) : State :=
  ((s.writeX .w32 0#5 (satAddU32Spec (s.readX .w32 0#5) (s.readX .w32 1#5))).setNZCV
    (addWithCarry (s.readX .w32 0#5) (s.readX .w32 1#5) false).2).setPC (s.readX .w64 30#5)

/-- What the rows compare at return: all of X0, the flags, the PC. Plain values, so `decide`
compares them. A register state holds a function, so two states are not compared by
`decide`. The other registers, SP and the memory are not in it; for them see
`SatAddU32.final_other`, `SatAddU32.final_sp` and `SatAddU32.returns`. The rows of
`clamp_i32` compare the same three values and use this structure; for the rest see
`ClampI32.final_other`, `ClampI32.final_sp` and `ClampI32.returns`. -/
structure Observed where
  /-- All 64 bits of X0. -/
  x0 : BitVec 64
  /-- The flags N, Z, C, V. -/
  nzcv : NZCV
  /-- The program counter. -/
  pc : BitVec 64
deriving DecidableEq, Repr

/-- The observation of a machine state: X0 read at 64 bits, the flags, the PC. -/
def observe (m : MState) : Observed := ⟨m.core.readX .w64 0#5, m.core.nzcv, m.core.pc⟩

end SatAddU32

/-! ## The fixture `clamp_i32` -/

/-- The fixture `clamp_i32`, seven words:

| offset | word | instruction |
|---|---|---|
| `0x00` | `6b01001f` | `CMP W0, W1` |
| `0x04` | `5400008b` | `B.LT` to offset `0x14` |
| `0x08` | `6b02001f` | `CMP W0, W2` |
| `0x0c` | `1a82d000` | `CSEL W0, W0, W2, LE` |
| `0x10` | `d65f03c0` | `RET` |
| `0x14` | `2a0103e0` | `MOV W0, W1` |
| `0x18` | `d65f03c0` | `RET` |

There are two ways from the entry to a RET. If `x < lo` as signed numbers, the B.LT is
taken and four instructions run: CMP, B.LT, MOV, RET. If not, five run: CMP, B.LT, CMP,
CSEL, RET.

Source: `tools/aarch64-difftest/fixtures/pinned/words.txt`, function `clamp_i32` of
`arith.o`, offsets `0x00` to `0x18`. That listing was made with
`aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0`, flags
`-O2 -fno-tree-loop-distribute-patterns`, and
`GNU assembler (GNU Binutils for Debian) 2.44`, from
`examples/elf-ladder/01-leaf-arith/arith.c:17-21`. `clampI32_decodes` of
`Silmaril.Machine.AArch64.Fixtures.Thms` gives the seven decoded instructions. -/
def clampI32 : Fixture where
  name := "clamp_i32"
  words := [0x6b01001f#32, 0x5400008b#32, 0x6b02001f#32, 0x1a82d000#32, 0xd65f03c0#32,
    0x2a0103e0#32, 0xd65f03c0#32]
  provenance :=
    "tools/aarch64-difftest/fixtures/pinned/words.txt, clamp_i32 (arith.o); " ++
    "compiler aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0, " ++
    "flags -O2 -fno-tree-loop-distribute-patterns; " ++
    "assembler GNU assembler (GNU Binutils for Debian) 2.44"

/-- The C function, on 32-bit vectors:
`if (x < lo) return lo; if (x > hi) return hi; return x;`.

Source: `examples/elf-ladder/01-leaf-arith/arith.c:17-21`, transcribed by hand. The three
arguments and the result are `int`, which is 32 bits in both data models of the procedure
call standard (release 2026Q3, "Scope"; quoted at `satAddU32Spec`), and signed (Table 3,
"Mapping of C & C++ built-in data types": `[signed] int` is a "signed word"). `BitVec.slt`
compares two vectors as signed (two's complement) numbers, so `x.slt lo` is the C `x < lo`
and `hi.slt x` is the C `x > hi`. The comparisons are in the order of the source: when
`lo > hi` and both hold, the result is `lo`. On integers this is `clampI32Spec_toInt` of
`Silmaril.Machine.AArch64.Fixtures.Thms`. -/
def clampI32Spec (x lo hi : BitVec 32) : BitVec 32 :=
  if x.slt lo then lo else if hi.slt x then hi else x

namespace ClampI32

/-- The address of the code in the examples: `0x1000`. A choice of this model. -/
def base : BitVec 64 := 0x1000#64

/-- The return address of the examples: `0x4000`, the value of X30 in `entry`. A choice of
this model; it is not an address of the code (`0x1000` to `0x101B`). -/
def returnAddress : BitVec 64 := 0x4000#64

/-- The memory of the examples: the seven words at `base`, in one region of 28 bytes that
is readable and executable, and nothing else. It is an `abbrev`, so that the rewriting step
of the recipe sees the image. -/
abbrev memory : Memory := clampI32.memory base

/-- X0 = `x0`, X1 = `x1`, X2 = `x2`, X30 = `returnAddress`, PC = `base`; every other
register, SP and the flags zero. `x` is W0, `lo` is W1 and `hi` is W2 (AAPCS64 A.1, C.9);
bits 63:32 of X0, X1 and X2 are unspecified at entry, so they are parameters here.

Source for the places of the arguments: Procedure Call Standard for the Arm® 64-bit
Architecture (AArch64), release 2026Q3 (3rd November 2026), "Parameter passing rules". The
rules are quoted at `SatAddU32.entry`. Rule A.1 starts the register number NGRN at zero,
and rule C.9 copies an integral argument of at most 8 bytes "to the least significant bits
in x[NGRN]" and then: "The NGRN is incremented by one." So the three `int` arguments `x`,
`lo` and `hi` are the low 32 bits of X0, X1 and X2, in this order; the result is the low 32
bits of X0 ("Result return"); and X30 holds the address to return to, here `returnAddress`.

The zeros in the other registers, in SP and in the flags are a choice for the examples. The
all-inputs theorem `ClampI32.returns` does not use `entry`: it holds for every state whose
PC is `base` and whose X30 is not an address of the code. -/
def entry (x0 x1 x2 : BitVec 64) : State :=
  (((({ regs := fun _ => 0#64, sp := 0#64, pc := base,
        nzcv := ⟨false, false, false, false⟩ } : State).writeX .w64 0#5 x0).writeX .w64 1#5
    x1).writeX .w64 2#5 x2).writeX .w64 30#5 returnAddress

/-- The first comparison of the C source on the state `s` at entry: `x < lo`, with `x` = W0
and `lo` = W1 read as signed 32-bit numbers. It says which way the run goes: the B.LT at
offset `0x04` is taken exactly when it is `true`. -/
def below (s : State) : Bool := (s.readX .w32 0#5).slt (s.readX .w32 1#5)

/-- The number of instructions from entry to return: 4 when `x < lo` (CMP, B.LT, MOV, RET),
and 5 when not (CMP, B.LT, CMP, CSEL, RET). -/
def steps (s : State) : Nat := if below s then 4 else 5

/-- The state at return, from the state `s` at entry: W0 written with `clampI32Spec` of the
entry W0, W1 and W2 (a 32-bit write), flags those of the last CMP that ran, PC = entry X30.

The write is `X{32}(0) = …`, which clears bits 63:32 of X0 (Arm ARM C1.2.6.1, p. C1-351);
it is the write of the MOV when `x < lo`, and of the CSEL when not. The flags differ with
the way taken. When `x < lo`, only `CMP W0, W1` ran, and the flags are those of
`AddWithCarry{32}(W0, NOT W1, '1')` (`subs_addsub_shift.xml:231-240`). When not,
`CMP W0, W2` ran after it, and the flags are those of `AddWithCarry{32}(W0, NOT W2, '1')`.
B.LT, MOV, CSEL and RET write no flag. Every other register and SP are those of `s`. -/
def final (s : State) : State :=
  ((s.writeX .w32 0#5
      (clampI32Spec (s.readX .w32 0#5) (s.readX .w32 1#5) (s.readX .w32 2#5))).setNZCV
    (if below s then (addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 1#5)) true).2
      else (addWithCarry (s.readX .w32 0#5) (~~~(s.readX .w32 2#5)) true).2)).setPC
    (s.readX .w64 30#5)

end ClampI32

/-! ## The fixture `strlen` -/

/-- The fixture `strlen`, nine words:

| offset | word | instruction |
|---|---|---|
| `0x00` | `39400001` | `LDRB W1, [X0]` |
| `0x04` | `340000c1` | `CBZ W1` to offset `0x1c` |
| `0x08` | `aa0003e1` | `MOV X1, X0` |
| `0x0c` | `38401c22` | `LDRB W2, [X1, #1]!` |
| `0x10` | `35ffffe2` | `CBNZ W2` to offset `0x0c` |
| `0x14` | `cb000020` | `SUB X0, X1, X0` |
| `0x18` | `d65f03c0` | `RET` |
| `0x1c` | `d2800000` | `MOV X0, #0` |
| `0x20` | `d65f03c0` | `RET` |

The first byte of the string is loaded at `0x00` and tested at `0x04`. If it is zero, the
CBZ is taken and four instructions run: LDRB, CBZ, MOV (the MOVZ at `0x1c`), RET. If not,
X1 gets a copy of the pointer, and the two instructions at `0x0c` and `0x10` are a loop:
the LDRB adds 1 to X1 and loads the byte there, and the CBNZ goes back while that byte is
not zero. After the loop X1 is the address of the zero byte, and SUB writes its distance
from the start of the string to X0. For a string of `n ≥ 1` characters the loop runs `n`
times, and `2 * n + 5` instructions run: LDRB, CBZ, MOV, `n` times LDRB and CBNZ, SUB, RET.

Source: `tools/aarch64-difftest/fixtures/pinned/words.txt`, function `strlen` of
`libmini.o`, offsets `0x00` to `0x20`. That listing was made with
`aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0`, flags
`-O2 -fno-tree-loop-distribute-patterns`, and
`GNU assembler (GNU Binutils for Debian) 2.44`, from
`examples/elf-ladder/common/libmini.c:50-54`, here put on one line:

```
usize strlen(const char *s) { const char *p = s; while (*p) p++; return (usize)(p - s); }
```

`usize` is `unsigned long` (`examples/elf-ladder/common/rt.h:16`). `strlen_decodes` of
`Silmaril.Machine.AArch64.Fixtures.Thms` gives the nine decoded instructions. -/
def strlen : Fixture where
  name := "strlen"
  words := [0x39400001#32, 0x340000c1#32, 0xaa0003e1#32, 0x38401c22#32, 0x35ffffe2#32,
    0xcb000020#32, 0xd65f03c0#32, 0xd2800000#32, 0xd65f03c0#32]
  provenance :=
    "tools/aarch64-difftest/fixtures/pinned/words.txt, strlen (libmini.o); " ++
    "compiler aarch64-linux-gnu-gcc (Debian 14.2.0-19) 14.2.0, " ++
    "flags -O2 -fno-tree-loop-distribute-patterns; " ++
    "assembler GNU assembler (GNU Binutils for Debian) 2.44"

namespace Strlen

/-- The address of the code in the theorems and in the examples: `0x1000`. A choice of this
model. The CBZ and the CBNZ name their targets by an offset from their own address, but
nothing is stated for another address. -/
def base : BitVec 64 := 0x1000#64

/-- The return address of the examples: `0x4000`, the value of X30 in `entry`. A choice of
this model; it is not an address of the code (`0x1000` to `0x1023`). -/
def returnAddress : BitVec 64 := 0x4000#64

/-- The number of instructions from entry to return for a string of `n` characters: 4 for
the empty string (LDRB, CBZ, MOVZ, RET), and `2 * n + 5` otherwise (LDRB, CBZ, MOV, `n`
times LDRB and CBNZ, SUB, RET). -/
def steps (n : Nat) : Nat := if n = 0 then 4 else 2 * n + 5

/-- The register state at return, from the state `s` at entry and the length `n` of the
string.

* `n = 0`: X1 = 0, X0 = 0, X2 as in `s`. X1 is the first byte of the string, which is zero,
  written by `LDRB W1, [X0]`: `X{32}(t) = ZeroExtend{32}(data)` (`ldrb_imm.xml:321`), a
  32-bit write, which clears bits 63:32 (Arm ARM DDI 0487 M.d, C1.2.6.1, p. C1-351). X0 is
  written by `MOVZ X0, #0`, a 64-bit write (`movz.xml:151-155`).
* `n > 0`: X2 = 0, X1 = entry X0 + `n`, X0 = `n`. X2 is the last byte loaded by
  `LDRB W2, [X1, #1]!`, the zero byte that ends the string, again a 32-bit write. X1 is the
  address of that byte: the entry X0 plus `n`, added on 64 bits, so it wraps at `2^64`. X0
  is `n` as a 64-bit number, written by `SUB X0, X1, X0`: the difference of the two
  addresses on 64 bits.

In both cases the PC is the entry X30, and the flags, SP and every register other than X0,
X1 and X2 are those of `s`: no instruction of the fixture writes a flag or SP.

`n` is a parameter here. This definition does not look at the memory, so it does not say
that `n` is the length of a string. `Strlen.returns` of
`Silmaril.Machine.AArch64.Fixtures.Thms` does, under its hypotheses on the bytes at X0.
`Strlen.final_x0`, `final_pc`, `final_frame`, `final_other`, `final_scratch_zero` and
`final_scratch_pos` there say what the state is, register by register. -/
def final (s : State) (n : Nat) : State :=
  if n = 0 then
    ((s.writeX .w32 1#5 0#32).writeX .w64 0#5 0#64).setPC (s.readX .w64 30#5)
  else
    (((s.writeX .w32 2#5 0#32).writeX .w64 1#5 (s.readX .w64 0#5 + BitVec.ofNat 64 n)).writeX
      .w64 0#5 (BitVec.ofNat 64 n)).setPC (s.readX .w64 30#5)

/-- The data region of the examples: 16 bytes at `0x1_0000_0000`, readable and writable,
not executable. The base is at 4 GiB, so every address in it needs more than 32 bits. A
choice of this model. -/
def dataRegion : Region :=
  { base := 0x100000000, size := 16,
    permissions := { read := true, write := true, execute := false } }

/-- The data bytes of the examples, one block of 16 bytes at `0x1_0000_0000`:

| offset | bytes | what |
|---|---|---|
| `+0` to `+5` | `68 65 6c 6c 6f 00` | `"hello"` and its terminator |
| `+6`, `+7` | `61 00` | `"a"` and its terminator |
| `+8` to `+11` | `ff 80 01 00` | three bytes that are not letters, and a terminator |
| `+12` | `00` | the empty string |
| `+13` to `+15` | `78 79 7a` | `"xyz"`; the region ends before a terminator |

A string may start at any offset: at `+2` the bytes are `6c 6c 6f 00`, `"llo"`. -/
def dataImage : Image :=
  [(0x100000000, [0x68, 0x65, 0x6c, 0x6c, 0x6f, 0x00, 0x61, 0x00,
     0xff, 0x80, 0x01, 0x00, 0x00, 0x78, 0x79, 0x7a])]

/-- The memory of the examples: the nine words at `base`, in one region of 36 bytes that is
readable and executable (so a load from the code succeeds too), and the 16 data bytes of
`dataImage` in `dataRegion`. It is an `abbrev`, so that the rewriting step of the recipe
sees the image. The theorems about all strings do not use it: they hold for any memory that
holds the nine words. -/
abbrev memory : Memory := strlen.memory base [dataRegion] dataImage

/-- X0 = `x0`, X1 = `0xDEADBEEF_DEADBEEF`, X2 = `0xCAFEF00D_CAFEF00D`, X30 =
`returnAddress`, every other register zero, SP = `0x7ff8`, flags N = 1, Z = 0, C = 1,
V = 0, PC = `base`. The pointer `s` is all 64 bits of X0.

Source for the places of the argument and of the result: Procedure Call Standard for the
Arm® 64-bit Architecture (AArch64), release 2026Q3 (3rd November 2026). The rules of
"Parameter passing rules" and "Result return" are quoted at `SatAddU32.entry`: rule A.1
starts the register number NGRN at zero, and rule C.9 copies an argument of "Integral or
Pointer Type" of at most 8 bytes to X0. Here the argument is a pointer, and all of X0 is
the argument: "Code and data pointers are 64-bit unsigned types" ("Pointers"). The result
is a `usize`, that is an `unsigned long`, which is an "unsigned double-word" in the data
model LP64 (Table 4, "C/C++ type variants by data model"; "LP64: SysV-like variant where
int is 32-bit, but long int and pointer are 64-bit", "Scope"). So the result is all 64
bits of X0, and the fixture writes all 64: the SUB at offset `0x14` and the MOVZ at `0x1c`
are 64-bit instructions. In the data model LLP64 an `unsigned long` has 32 bits; the words
of this fixture are not those of that model. X30 holds the address to return to, here
`returnAddress`.

The other values are a choice for the examples. X1 and X2 are not arguments, and the
fixture writes them, so they hold junk at entry: a row shows that the junk does not reach
the result and what the two registers hold at return. SP is `0x7ff8`, which is not a
multiple of 16. A load with SP as its base would be `unsupported` there
(`Silmaril.Machine.AArch64.Step.Defs`), and no instruction of `strlen` has SP as its base.
The flags are not all zero, so a row shows that they are kept. The theorems about all
strings do not use `entry`. -/
def entry (x0 : BitVec 64) : State :=
  (((({ regs := fun _ => 0#64, sp := 0x7ff8#64, pc := base,
        nzcv := ⟨true, false, true, false⟩ } : State).writeX .w64 0#5 x0).writeX .w64 1#5
    0xDEADBEEFDEADBEEF#64).writeX .w64 2#5 0xCAFEF00DCAFEF00D#64).writeX .w64 30#5 returnAddress

/-- What the rows of `strlen` compare at return: all of X0, X1 and X2, SP, the flags and
the PC. Plain values, so `decide` compares them. X1 and X2 are in it because the fixture
writes them, SP and the flags because it must keep them. The other registers and the memory
are not in it; for them see `Strlen.final_other` and `Strlen.returns` of
`Silmaril.Machine.AArch64.Fixtures.Thms`. `SatAddU32.Observed` is not used here: it has X0,
the flags and the PC only. -/
structure Observed where
  /-- All 64 bits of X0: the result. -/
  x0 : BitVec 64
  /-- All 64 bits of X1. -/
  x1 : BitVec 64
  /-- All 64 bits of X2. -/
  x2 : BitVec 64
  /-- The stack pointer. -/
  sp : BitVec 64
  /-- The flags N, Z, C, V. -/
  nzcv : NZCV
  /-- The program counter. -/
  pc : BitVec 64
deriving DecidableEq, Repr

/-- The observation of a machine state: X0, X1 and X2 read at 64 bits, SP, the flags, the
PC. -/
def observe (m : MState) : Observed :=
  ⟨m.core.readX .w64 0#5, m.core.readX .w64 1#5, m.core.readX .w64 2#5, m.core.sp,
    m.core.nzcv, m.core.pc⟩

end Strlen

end Silmaril.Machine.AArch64
