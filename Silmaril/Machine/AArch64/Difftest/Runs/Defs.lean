module

public import Silmaril.Machine.AArch64.Difftest.Defs
public import Silmaril.Machine.AArch64.Fixtures.Defs

/-!
# AArch64 fixture runs: replay in Lean

`data/aarch64/difftest/fixtures.native.txt` records how a real arm64 CPU ran the three
fixture functions (`sat_add_u32`, `clamp_i32`, `strlen`, module
`Silmaril.Machine.AArch64.Fixtures.Defs`) whole, each from a chosen start state, until the
function returned or faulted. The runs, their start states and their expected results are
in `tools/aarch64-difftest/runs.txt`; the harness, the run line format and the run result
rule are in `tools/aarch64-difftest/README.md`. This module reads the file, builds the start
state of each run as an `MState`, runs `MState.step` until the run returns or stops, and
compares the end with what the CPU did. Each run gets a `Verdict`
(`Silmaril.Machine.AArch64.Difftest.Defs`); `report` collects them. It also checks that the
CPU line holds the run's `expect` line of `runs.txt`.

## The Lean run

The start state is that of the line (see "The start state" below), with the PC at
`0x70000000`, the first fixture word. Before each step: if the PC is the start X30, the
return address, and not the address of a fixture word, the run has **returned** with this
state. Otherwise `MState.step`: `retired next` continues from `next`; any other outcome
**stops** the run with that outcome and the state before the step. After `fuel` steps
without a return or a stop, the run is **out of fuel**.

## The comparison rule

`Run.verdict` first checks that the CPU line is one the harness can produce for the run
(`Run.cpu`); if not, the verdict is `harness`, whatever Lean says. Then, if Lean's run
stopped with `unsupported`, the model makes no claim, and the verdict is `noClaim`. A run
out of fuel is `differ`. Otherwise Lean must give what the table says; anything else is
`differ`.

| CPU line | `harness` if | Lean must |
|---|---|---|
| `returned` | stop not SIGTRAP; PC ≠ start X30 | have returned, with the recorded state |
| `fault` | PC not a fixture word; as a case | have stopped at the PC, as below |
| `timeout`, `error`, `crash` | always | – |

"The recorded state" is X0–X30, SP, PC, NZCV and memory. A `fault` line asks for the
outcome below, with the recorded registers but the excluded ones, and the recorded memory,
in the state before the step that stopped.

A `fault` line is classed by the rule of a case (`Vector.cpu`), applied to the fixture word
at the line's PC: SIGTRAP must be `trapped` with the BRK immediate of the word; SIGSEGV or
SIGBUS with EC `0x20` or `0x22` and `fetch=bad` must be `fetchFault`; with EC `0x24` and
`fetch=ok`, `dataFault`; EC `0x26` and SIGILL leave only `unsupported`. A SIGSEGV or SIGBUS
line without an ESR record, an EC that does not match `fetch=`, any other EC, any other
signal and SIGILL with an ESR record are `harness` lines. The harness writes `fetch=ok` on a
run line: the code page is `r-x` and the PC is that of a fixture word.

The words of the line must be those of the Lean fixture its `fixture=` names; the start PC
must be `0x70000000` and the code page `r-x`. Otherwise the line is a `harness` line.

"With the recorded memory" means: the regions are those of the start state, and the bytes
are the start bytes with the `mem=` bytes written over them.

For a `dataFault`, the line's `addr=` must also be the address of the access, computed from
the state before the faulting step by `accessAddress`, from the Operation sections of
`ldrb_imm.xml`, `ldr_imm_gen.xml` and `str_imm_gen.xml` (A64 ISA XML 2026-09), not by the
model's `exec`. `addr=` is `si_addr`, which Linux takes from FAR_EL1, whose field
`VA, bits [63:0]` is the "Faulting Virtual Address for synchronous exceptions taken to EL1.
Exceptions that set the FAR_EL1 are Instruction Aborts (EC 0x20 or 0x21), Data Aborts (EC
0x24 or 0x25), PC alignment faults (EC 0x22), and Watchpoints (EC 0x34 or 0x35)." (Arm ARM
DDI 0487 M.d, D24.2.47, from p. D24-8852.)

The ESR classes are those of a case: the EC field of `ESR_EL1` (D24.2.44), `0x20`, `0x22`,
`0x24` and `0x26` on p. D24-8643, `0x3C` on p. D24-8645.

## The PC of a fault

"For synchronous exceptions other than exception generating instructions, the preferred
exception return address is the address of the instruction that generates the exception."
(R_QYCWH, Arm ARM D1.4.1.5, p. D1-7216.) The PC of a `fault` line is therefore that of the
faulting instruction, and Lean's state before the step that stopped must have that PC.

## The registers of a fault

A Data Abort is precise, and the definition of a precise exception (R_TNVSL, Arm ARM
D1.4.1.4, p. D1-7214) permits, "For synchronous Data Abort and Watchpoint exceptions that
are generated from load or store instructions executed in AArch64 state":

* "If the instruction was a load to either the base address register or the offset
  register, that register is restored to the original value, and any other destination
  registers become UNKNOWN."
* "If the instruction was a load that does not load the base address register or the
  offset register, then the destination registers become UNKNOWN."

So the registers the faulting instruction writes are not compared (`excluded`, from the
decoded faulting word): for a load (LDRB, LDR), its target `Rt`; for a load or a store with
writeback (pre-index, post-index), its base `Rn` too. Arm does not say whether a writeback
register is a "destination register"; leaving it out is the conservative reading. `Rt = 31`
is the zero register, which is no register, and is never excluded; `Rn = 31` is SP, which is
then excluded. A store writes no register but its base. Every other X register, SP, NZCV
and the PC are compared with the state before the step.

## What is not compared

As for a case: the SIMD&FP registers, PSTATE bits other than NZCV, `si_code`, the bytes of
the code page, and the ESR other than its EC. Memory outside the data pages leaves no trace
in `mem=`. For a fault, the excluded registers above. The number of steps of a run is not
recorded, and not compared.

## The start state

Registers from the `in` part of the line. Memory: the code page, `r-x`, and each listed data
page with its permissions. Every byte of every page has a value: in the code page, the
fixture's words from offset 0 and the stop word `d43a3fe0` at every other 4-byte offset; in
a data page, the listed bytes at their offset and zeros elsewhere. The byte table starts from
the shared `baseBytes` of the cases.

## Status of these checks

The checks in `Silmaril.Machine.AArch64.Difftest.Runs.Checks` are compiled evaluations
(`#guard`): tests, not proofs, and no theorem depends on them.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Difftest.Runs

open Silmaril.Process (Memory Region Permissions Byte ByteMemory)

/-! ## The files -/

/-- The native run file, as recorded on an arm64 CPU. -/
def raw : String := include_str "../../../../../data/aarch64/difftest/fixtures.native.txt"

/-- The sha256 of `raw`'s file. As for `Difftest.rawSha256`: a new run file must come with a
new value here, and `tools/aarch64-difftest/check-vectors.sh` fails unless this value,
`data/aarch64/difftest/SHA256SUMS` and the file agree. -/
def rawSha256 : String := "36c29d6f140b84de7f1ce87844178673b5195a240e5d16ca7bf576592a4f53a5"

/-- The run file the harness was built from. -/
def runsRaw : String := include_str "../../../../../tools/aarch64-difftest/runs.txt"

/-- The ids of the runs of a run file, in file order: its `run <id>` lines. -/
def runIds (runsRaw : String) : List String :=
  (runsRaw.splitOn "\n").filterMap fun line =>
    match (line.splitOn " ").filter (· ≠ "") with
    | ["run", id] => some id
    | _ => none

/-- The layout of a run file, as its `# layout:` header states it: that of a case file
(`layoutLine`), with the fixture's words from offset 0 of the code page. -/
def layoutLine : String :=
  "; ".intercalate
    [ "code 0000000070000000 size 10000 fill d43a3fe0 words-at 0",
      "d0 0000000070010000 size 10000", "d1 0000000070020000 size 10000",
      "d2 0000000070030000 size 10000", "d3 0000000070040000 size 10000",
      "page bytes after the listed ones 00",
      "window 000000006ff00000-0000000070100000 otherwise unmapped" ]

/-- The most steps a Lean run takes. The longest run, `strlen-255`, takes 515. -/
def fuel : Nat := 2048

/-! ## The `expect` lines of `runs.txt` -/

/-- What a run of `runs.txt` expects of the CPU. -/
inductive Expect where
  /-- `expect returned x0=<16 hex> [nzcv=<1 hex>]`. -/
  | returned (x0 : BitVec 64) (nzcv : Option NZCV)
  /-- `expect fault <signal> pc=<16 hex> addr=<16 hex>`. -/
  | fault (signal : String) (pc addr : BitVec 64)
  deriving DecidableEq, Repr

/-- One `expect` line, as its words. -/
def Expect.parse? : List String → Option Expect
  | ["expect", "returned", x0] => do pure (.returned (← hex64? (← field? "x0" x0)) none)
  | ["expect", "returned", x0, nzcv] => do
    pure (.returned (← hex64? (← field? "x0" x0)) (some (← nzcv? (← field? "nzcv" nzcv))))
  | ["expect", "fault", signal, pc, addr] => do
    guard (signal ∈ ["SIGSEGV", "SIGBUS", "SIGILL", "SIGTRAP"])
    pure (.fault signal (← hex64? (← field? "pc" pc)) (← hex64? (← field? "addr" addr)))
  | _ => none

/-- The `expect` line of each run of a run file, in file order: `none` if it does not parse.
A run is from its `run <id>` line to the next one. -/
def expectations (runsRaw : String) : List (String × Option Expect) :=
  let step (acc : Option String × List (String × Option Expect)) (line : String) :=
    match (line.splitOn " ").filter (· ≠ "") with
    | ["run", id] => (some id, acc.2)
    | words@("expect" :: _) =>
      match acc.1 with
      | some id => (acc.1, acc.2 ++ [(id, Expect.parse? words)])
      | none => acc
    | _ => acc
  ((runsRaw.splitOn "\n").foldl step (none, [])).2

/-- Why a CPU line breaks its run's `expect` line, if it does. A `returned` run line is
`Observed.retired` (see `Run`). -/
def Expect.failure? (e : Expect) (o : Observed) : Option String :=
  match e, o with
  | .returned x0 nzcv, .retired _ after _ =>
    if after.x.getD 0 0 ≠ x0 then
      some s!"x0: cpu {hexOf 16 (after.x.getD 0 0).toNat} expect {hexOf 16 x0.toNat}"
    else match nzcv with
      | some f =>
        if after.nzcv ≠ f then
          some s!"nzcv: cpu {hexOf 1 (nzcvNat after.nzcv)} expect {hexOf 1 (nzcvNat f)}"
        else none
      | none => none
  | .fault signal pc addr, .fault s _ a _ _ after _ =>
    if s ≠ signal then some s!"signal: cpu {s} expect {signal}"
    else if after.pc ≠ pc then
      some s!"pc: cpu {hexOf 16 after.pc.toNat} expect {hexOf 16 pc.toNat}"
    else if a ≠ addr then some s!"addr: cpu {hexOf 16 a.toNat} expect {hexOf 16 addr.toNat}"
    else none
  | .returned .., _ => some "expect returned, the cpu did not return"
  | .fault .., _ => some "expect fault, the cpu did not fault"

/-! ## Run lines -/

/-- A data page of a run: a page as for a case, whose listed bytes start at `offset`. -/
structure RunPage where
  page : Page
  offset : Nat
  deriving DecidableEq, Repr

/-- One page as `d<i>:<perm>:<hex bytes>`, or `d<i>:<perm>@<offset, 4 hex>:<hex bytes>` when
the offset is not 0. The listed bytes must end inside the page. -/
def runPage? (s : String) : Option RunPage := do
  match s.splitOn ":" with
  | [name, permOffset, bytes] =>
    let (perm, offset) ← match permOffset.splitOn "@" with
      | [perm] => some (perm, 0)
      | [perm, offset] => do
        let o ← hex? 4 offset
        guard (o ≠ 0)
        pure (perm, o)
      | _ => none
    let page ← page? s!"{name}:{perm}:{bytes}"
    guard (offset + page.bytes.length ≤ pageSize)
    pure ⟨page, offset⟩
  | _ => none

/-- The `pages=` list of a run: `-`, or pages separated by commas. -/
def runPages? (s : String) : Option (List RunPage) :=
  if s = "-" then some [] else (s.splitOn ",").mapM runPage?

/-- The `words=` list: 8 hex digits each, separated by commas. -/
def words? (s : String) : Option (List (BitVec 32)) :=
  (s.splitOn ",").mapM fun w => (hex? 8 w).map (BitVec.ofNat 32)

/-- The `out` part of a run line. A `returned` result is read as the `retired` result of a
case: the same tokens after the first. A `fault` or `timeout` result is read as for a case;
an `error` result is not read (the line is then a broken line, `brokenLine?`). -/
def runObserved? : List String → Option Observed
  | "returned" :: rest => observed? ("retired" :: rest)
  | result@("fault" :: _) => observed? result
  | result@("timeout" :: _) => observed? result
  | _ => none

/-- One run of the run file. -/
structure Run where
  id : String
  /-- The name of the fixture, as `runs.txt` names it. -/
  fixture : String
  /-- The words put at the start of the code page. -/
  words : List (BitVec 32)
  /-- The start registers. -/
  start : Registers
  /-- The permissions of the code page. -/
  code : Permissions
  /-- The data pages the run maps. -/
  pages : List RunPage
  /-- What the CPU did. `retired stop after mem` stands for the `returned` result. -/
  observed : Observed
  deriving DecidableEq, Repr

/-- One run line: `<id> in fixture= words= <registers> code= pages= out <result>`. -/
def Run.parse? (line : String) : Option Run := do
  match line.splitOn " " with
  | id :: "in" :: fixture :: words :: rest =>
    let regs := rest.take 34
    match rest.drop 34 with
    | code :: pages :: "out" :: result =>
      pure ⟨id, ← field? "fixture" fixture, ← words? (← field? "words" words),
        ← registers? regs, ← permissions? (← field? "code" code),
        ← runPages? (← field? "pages" pages), ← runObserved? result⟩
    | _ => none
  | _ => none

/-- A line that names a run but records no result: `<id> crash …`, `<id> error …`, or a run
line whose result is `error …`. Gives the id and the rest of the line from `crash`, `error`
or `out`. -/
def brokenLine? (line : String) : Option (String × String) :=
  match line.splitOn " " with
  | id :: rest@("crash" :: _) => some (id, " ".intercalate rest)
  | id :: rest@("error" :: _) => some (id, " ".intercalate rest)
  | id :: "in" :: rest =>
    match rest.dropWhile (· ≠ "out") with
    | out@("out" :: "error" :: _) => some (id, " ".intercalate out)
    | _ => none
  | _ => none

/-! ## The start state -/

/-- The fixture of a name: `satAddU32`, `clampI32` or `strlen`, by `Fixture.name`. -/
def fixture? (name : String) : Option Fixture :=
  [satAddU32, clampI32, strlen].find? (·.name = name)

/-- The start X30: the address the run returns to. -/
def Run.returnAddress (r : Run) : BitVec 64 := r.start.x.getD 30 0

/-- `pc` is the address of a fixture word of the run (4-aligned, from `codeBase`). -/
def Run.inWords (r : Run) (pc : BitVec 64) : Bool :=
  codeBase ≤ pc.toNat ∧ pc.toNat < codeBase + 4 * r.words.length

/-- The fixture word at `pc`, if `pc` is the address of one. -/
def Run.wordAt? (r : Run) (pc : BitVec 64) : Option (BitVec 32) :=
  if r.inWords pc ∧ (pc.toNat - codeBase) % 4 = 0 then r.words[(pc.toNat - codeBase) / 4]?
  else none

/-- The regions of a run: the code page, then each listed data page. -/
def Run.regions (r : Run) : List Region :=
  ⟨codeBase, pageSize, r.code⟩ ::
    r.pages.map fun p => ⟨dataBase p.page.index, pageSize, p.page.permissions⟩

/-- The start bytes of a run: `baseBytes` with the run's words from offset 0 of the code page
and each listed page's bytes from its offset. -/
def Run.bytes (r : Run) : ByteMemory :=
  let code := r.words.zipIdx.flatMap fun (w, i) => wordAt (codeBase + 4 * i) w
  let listed := r.pages.flatMap fun p =>
    p.page.bytes.zipIdx.map fun (b, i) => (dataBase p.page.index + p.offset + i, b)
  (baseBytes.insertMany code).insertMany listed

/-- The start state of a run. -/
def Run.initial (r : Run) : MState := ⟨r.start.state, ⟨r.regions, r.bytes⟩⟩

/-! ## The Lean run -/

/-- How a Lean run ends. -/
inductive RunEnd where
  /-- The PC reached the return address; `final` is the state there. -/
  | returned (final : MState)
  /-- A step gave `outcome`, which is not `retired`; `before` is the state before it. -/
  | stopped (outcome : Outcome) (before : MState)
  /-- `fuel` steps retired without a return. -/
  | outOfFuel

/-- Run from `m` for at most `fuel` steps (see the module documentation). -/
def runFrom (r : Run) (fuel : Nat) (m : MState) : RunEnd :=
  if m.core.pc = r.returnAddress ∧ !r.inWords m.core.pc then .returned m
  else match fuel with
    | 0 => .outOfFuel
    | fuel + 1 =>
      match m.step with
      | .retired next => runFrom r fuel next
      | outcome => .stopped outcome m

/-! ## The faulting instruction -/

/-- Whether a load/store (immediate) operation loads: LDRB and LDR do, STR does not. -/
def loads : LoadStoreOp → Bool
  | .ldrb => true
  | .ldr _ => true
  | .str _ => false

/-- The registers left out of the comparison of a fault: X registers by number, and SP. -/
structure Excluded where
  x : List Nat
  sp : Bool
  deriving DecidableEq, Repr

/-- The registers a faulting word writes (module documentation, "The registers of a fault"):
for a load, `Rt` unless it is 31; with writeback, `Rn`, which is SP when it is 31. Nothing for
any other word. -/
def excluded (word : BitVec 32) : Excluded :=
  match decode word with
  | some (.loadStoreImm op rt rn index) =>
    let target := if loads op ∧ rt ≠ 31 then [rt.toNat] else []
    match index with
    | .unsignedOffset _ => ⟨target, false⟩
    | _ => if rn = 31 then ⟨target, true⟩ else ⟨target ++ [rn.toNat], false⟩
  | _ => ⟨[], false⟩

/-- The registers of a CPU line, with the excluded ones replaced by Lean's: the comparison of
the result with Lean's state then ignores them. -/
def excludeRegisters (cpu : Registers) (ex : Excluded) (lean : State) : Registers :=
  { cpu with
    sp := if ex.sp then lean.sp else cpu.sp
    x := (List.finRange 31).map fun i =>
      if i.val ∈ ex.x then lean.regs i else cpu.x.getD i.val 0 }

/-- The address a load or store (immediate) word accesses, from the register state `s`
before it; `none` for any other word. From the Operation section shared by the three
encodings of `ldrb_imm.xml` (`:303-318`), `ldr_imm_gen.xml` (`:378-393`) and
`str_imm_gen.xml` (`:371-386`):

```
if n == 31 then
    CheckSPAlignment();
    address = SP{64}();
else
    address = X{64}(n);
end;

if !postindex then
    address = AddressAdd(address, offset, accdesc);
end;
```

with `postindex` and `offset` from the Decode section of each encoding (`ldrb_imm.xml:108-110`,
`:178-180`, `:241-243`; `ldr_imm_gen.xml:126-129`, `:215-218`, `:297-300`; `str_imm_gen.xml`
`:120-123`, `:209-212`, `:291-294`): post-index `SignExtend{}(imm9)` with `postindex` true;
pre-index `SignExtend{}(imm9)`; unsigned offset `LSL(ZeroExtend{64}(imm12), scale)` with
`scale = UInt(size)`, the word's bits 31:30 (LDRB writes `LSL(…, 0)`, and its `size` is
`00`). `AddressAdd` is `base + offset` and then `PointerAddCheckAtEL`, a check of FEAT_CPA2
(`shared_pseudocode.xml:43839-43844`), which this replay leaves out. The address a
post-index access uses is the base. -/
def accessAddress (s : State) (word : BitVec 32) : Option (BitVec 64) :=
  match decode word with
  | some (.loadStoreImm _ _ rn index) =>
    let base := if rn = 31 then s.sp else s.readX .w64 rn
    let scale := (word.extractLsb' 30 2).toNat
    match index with
    | .postIndex _ => some base
    | .preIndex imm9 => some (base + imm9.signExtend 64)
    | .unsignedOffset imm12 => some (base + (imm12.setWidth 64 <<< scale))
  | _ => none

/-! ## Verdicts -/

/-- What the CPU did in a run line that passes the `harness` checks; otherwise the reason it
does not. A `fault` line is classed by `Vector.cpu`, the rule of a case, for the fixture word
at its PC; `Vector.cpu` reads no field of that case but its word and the result. -/
def Run.cpu (r : Run) : Except String NoClaimCause :=
  if r.start.pc.toNat ≠ codeBase then .error s!"start pc {hexOf 16 r.start.pc.toNat}"
  else if r.code ≠ ⟨true, false, true⟩ then .error "code page not r-x"
  else match fixture? r.fixture with
    | none => .error s!"no fixture {r.fixture}"
    | some f =>
      if f.words ≠ r.words then .error s!"the words are not those of {r.fixture}"
      else match r.observed with
        | .retired stop after _ =>
          if stop ≠ "SIGTRAP" then .error s!"returned at a stop by {stop}"
          else if after.pc ≠ r.returnAddress then
            .error s!"returned at pc {hexOf 16 after.pc.toNat}, not the start x30"
          else .ok .retired
        | .timeout pc => .error s!"timeout pc {hexOf 16 pc.toNat}"
        | o@(.fault _ _ _ _ _ after _) =>
          match r.wordAt? after.pc with
          | none => .error s!"fault pc {hexOf 16 after.pc.toNat} is not a fixture word"
          | some word => Vector.cpu ⟨r.id, word, r.start, r.code, [], o⟩

/-- The Lean outcome a fault of class `cpu` at `word` asks for. -/
def faultMatches (cpu : NoClaimCause) (word : BitVec 32) : Outcome → Bool
  | .trapped imm => cpu = .trap ∧ imm = brkImm word
  | .fetchFault => cpu = .fetchFault
  | .dataFault => cpu = .dataFault
  | _ => false

/-- The verdict on one run (see the module documentation for the rule). -/
def Run.verdict (r : Run) : Verdict :=
  match r.cpu with
  | .error detail => .harness detail
  | .ok cpu =>
    -- One start state, for the Lean run and for the recorded bytes: when no byte was written,
    -- `bytesEq` then compares a table with itself, at once.
    let start := r.initial
    let regions := start.memory.regions
    let recorded (mem : List (Nat × Byte)) := start.memory.bytes.insertMany mem
    match runFrom r fuel start, r.observed with
    | .stopped (.unsupported _) _, _ => .noClaim cpu
    | .outOfFuel, _ => .differ s!"cpu {cpu.name}, lean out of fuel after {fuel} steps"
    | .returned m, .retired _ after mem =>
      match stateDiff after regions (recorded mem) m with
      | some d => .differ d
      | none => .agree
    | .stopped outcome before, .fault _ _ addr _ _ after mem =>
      let word := (r.wordAt? after.pc).getD 0
      if !faultMatches cpu word outcome then
        .differ s!"cpu {cpu.name}, lean {outcomeName outcome} at \
          {hexOf 16 before.core.pc.toNat}"
      else
        let cpuRegs := excludeRegisters after (excluded word) before.core
        match stateDiff cpuRegs regions (recorded mem) before with
        | some d => .differ d
        | none =>
          if cpu ≠ .dataFault then .agree
          else match accessAddress before.core word with
            | none => .differ "addr: the faulting word is no load or store"
            | some a =>
              if a = addr then .agree
              else .differ s!"addr: cpu {hexOf 16 addr.toNat} lean {hexOf 16 a.toNat}"
    | .returned m, _ =>
      .differ s!"cpu {cpu.name}, lean returned at {hexOf 16 m.core.pc.toNat}"
    | .stopped outcome before, _ =>
      .differ s!"cpu {cpu.name}, lean {outcomeName outcome} at \
        {hexOf 16 before.core.pc.toNat}"

/-! ## The report -/

/-- The verdicts of a run file. -/
structure Report where
  /-- The `# key: value` lines, in file order. -/
  header : List (String × String)
  /-- The lines that are neither a header or comment line, nor a run, nor a broken line. -/
  unparsed : List String
  /-- The ids of the runs and broken lines, in file order. -/
  ids : List String
  /-- How many runs agree. -/
  agree : Nat
  /-- The runs where Lean stopped with `unsupported`, with what the CPU did. -/
  noClaim : List (String × NoClaimCause)
  /-- The runs where Lean and the CPU differ, with what differs. -/
  differ : List (String × String)
  /-- The runs whose CPU line breaks the harness rule, and the broken lines, with why. -/
  harness : List (String × String)
  /-- The runs whose CPU line does not hold the `expect` line of `runs.txt`, with why. -/
  expectFailures : List (String × String)
  /-- The ids of the runs whose CPU line is a `fault`. -/
  faults : List String
  deriving BEq, Repr

/-- Read a run file and give the verdict on every run, and check every run against its
`expect` line in `runsRaw`. -/
def report (raw runsRaw : String) : Report :=
  let expects := expectations runsRaw
  let lines := (raw.splitOn "\n").filter fun l => l ≠ "" ∧ !l.startsWith "#"
  let step (r : Report) (line : String) : Report :=
    match Run.parse? line with
    | some run =>
      let r := { r with ids := r.ids ++ [run.id] }
      let r := match run.observed with
        | .fault .. => { r with faults := r.faults ++ [run.id] }
        | _ => r
      let failure := match expects.lookup run.id with
        | none => some "no expect line in runs.txt"
        | some none => some "the expect line does not parse"
        | some (some e) => e.failure? run.observed
      let r := match failure with
        | some d => { r with expectFailures := r.expectFailures ++ [(run.id, d)] }
        | none => r
      match run.verdict with
      | .agree => { r with agree := r.agree + 1 }
      | .noClaim c => { r with noClaim := r.noClaim ++ [(run.id, c)] }
      | .differ d => { r with differ := r.differ ++ [(run.id, d)] }
      | .harness d => { r with harness := r.harness ++ [(run.id, d)] }
    | none =>
      match brokenLine? line with
      | some (id, what) =>
        { r with ids := r.ids ++ [id], harness := r.harness ++ [(id, what)],
                 expectFailures := r.expectFailures ++ [(id, what)] }
      | none => { r with unparsed := r.unparsed ++ [line] }
  lines.foldl step ⟨header raw, [], [], 0, [], [], [], [], []⟩

/-! ## What the native file gives -/

/-- The `differ` runs of the native file that are understood: (id, detail, reason). None. -/
def explainedRuns : List (String × String × String) := []

/-- The ids of the fault runs of `runs.txt`. -/
def faultRunIds : List String :=
  ["strlen-fault-unmapped", "strlen-fault-noaccess", "strlen-fault-off-page",
    "strlen-fault-first-loop"]

end Silmaril.Machine.AArch64.Difftest.Runs
