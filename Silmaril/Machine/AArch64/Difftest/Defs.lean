module

public import Silmaril.Machine.AArch64.Step.Defs

/-!
# AArch64 differential vectors: replay in Lean

`data/aarch64/difftest/vectors.native.txt` records how a real arm64 CPU ran 301 single
instructions, each from a chosen start state (the harness, its formats and its result rule
are in `tools/aarch64-difftest/README.md`). This module reads that file, builds the start
state of each case as an `MState`, runs one `MState.step`, and compares the outcome with what
the CPU did. Each case gets a `Verdict`; `report` collects them.

## The comparison rule

`Vector.verdict` first checks that the CPU line is one the harness can produce at all; if
not, the verdict is `harness`, whatever Lean says. Then, if Lean's step is `unsupported`,
the model makes no claim, and the verdict is `noClaim`, naming what the CPU did. Otherwise
Lean must give what the table says; anything else is `differ`.

| CPU line | `harness` if | Lean must be |
|---|---|---|
| `retired` | never | `retired`, with the recorded X0–X30, SP, PC, NZCV and memory |
| `timeout pc=P` | `P` is not the start PC | `retired`, with the start state unchanged |
| `fault SIGTRAP` | an ESR with EC ≠ `0x3C` or ISS[15:0] ≠ word[20:5] | `trapped` word[20:5] |
| `fault SIGSEGV`/`SIGBUS`, EC `0x20` or `0x22` | `fetch=ok` | `fetchFault` |
| `fault SIGSEGV`/`SIGBUS`, EC `0x24` | `fetch=bad` | `dataFault` |
| `fault SIGSEGV`/`SIGBUS`, EC `0x26` | `fetch=bad` | only `unsupported` |
| `fault SIGSEGV`/`SIGBUS`, any other EC, or no ESR | always | – |
| `fault SIGILL` | never | only `unsupported` |
| any other signal | always | – |

"Retired with the recorded memory" means: the regions are those of the start state, and the
bytes are the start bytes with the `mem=` bytes written over them. A `timeout` is a branch to
the start PC (`b-self`, `ret-self`): the CPU ran the instruction again and again, so the
model must give back the start state.

The ESR is the Exception Syndrome Register (Arm ARM DDI 0487 M.d, D24.2.44, `ESR_EL1`), and
its EC field is bits 31:26. Its table of EC values starts at `0b000000`, "Unknown reason"
(p. D24-8641); the rule accepts four of `0b100000` to `0b100110` (p. D24-8643: `0x20`
"Instruction Abort from a lower Exception level", `0x22` "PC alignment fault exception",
`0x24` "Data Abort exception from a lower Exception level", `0x26` "SP alignment fault
exception") and `0b111100` (p. D24-8645: `0x3C` "BRK instruction execution in AArch64
state"); any other EC is a `harness` line. Only the EC is used for a
fault: Linux may rewrite the rest of the syndrome, for example for a fault at a kernel
address (`ldr-top`). Linux gives no ESR record for SIGTRAP (BRK) or SIGILL; one for SIGTRAP
is checked, one for SIGILL is a `harness` line. A `retired` line must have stopped at
SIGTRAP, SIGSEGV or SIGBUS, and a SIGTRAP or SIGILL line must have `fetch=ok`.

An SP alignment fault (EC `0x26`) and SIGILL are never `differ` against `unsupported`: the
model makes no claim for a load or a store through a misaligned SP, and `unsupported` is not
a claim that the CPU raises an Undefined Instruction exception. Conversely, a CPU line
`retired` against Lean `unsupported` is `noClaim` too: the model leaves out many words a CPU
runs.

## What is not compared

The SIMD&FP registers, PSTATE bits other than NZCV, `si_code` (qemu and Linux differ), the
bytes of the code page, and the register state of a `timeout` (only its PC is checked, by
the `harness` rule). Memory outside the data pages leaves no trace in `mem=`. A `fault` line
records the registers and memory after the fault; they are parsed but never compared, since
the model claims nothing about the state after a fault.

## The start state

Registers from the `in` part of the line. Memory: the code page with the case's code
permissions, and each listed data page with its permissions. Every byte of every region has
a value: in the code page, the case word at offset 0 and the stop word `d43a3fe0` at every
other 4-byte offset; in a data page, the listed bytes and then zeros. The byte table also
backs the data pages that the case does not map, with zeros: no region covers them, so no
access reaches them, and one shared table is built once for every case.

## Status of these checks

The checks in `Silmaril.Machine.AArch64.Difftest.Checks` are compiled evaluations
(`#guard`): tests, not proofs, and no theorem depends on them. `explained` lists the
`differ` lines that are understood. It is not a claim about Arm: it records where this
model, which assumes address tagging off, and a CPU running Linux, which turns it on, part.
-/

@[expose] public section

namespace Silmaril.Machine.AArch64.Difftest

open Silmaril.Process (Memory Region Permissions Byte ByteMemory)

/-! ## The files -/

/-- The native vector file, as recorded on an arm64 CPU. -/
def raw : String := include_str "../../../../data/aarch64/difftest/vectors.native.txt"

/-- The sha256 of `raw`'s file. Lake does not rebuild a module when a file it reads with
`include_str` changes, so a new vector file must come with a new value here, which rebuilds
this module and its checks; `tools/aarch64-difftest/check-vectors.sh` fails unless this value,
`data/aarch64/difftest/SHA256SUMS` and the file agree. -/
def rawSha256 : String := "175edf37e1b0fe134919fd2651542e487491a2b8f3dc1f2c6e4873d5f20f6eb2"

/-- The case file the harness was built from. -/
def casesRaw : String := include_str "../../../../tools/aarch64-difftest/cases.txt"

/-- The ids of the cases of a case file, in file order: its `case <id>` lines. -/
def caseIds (casesRaw : String) : List String :=
  (casesRaw.splitOn "\n").filterMap fun line =>
    match line.splitOn " " with
    | ["case", id] => some id
    | _ => none

/-! ## The layout -/

/-- The address of the code page. -/
def codeBase : Nat := 0x70000000

/-- The size of every page: 64 KiB. -/
def pageSize : Nat := 0x10000

/-- The stop word, `brk #0xd1ff`: it fills the code page after the case word. -/
def stopWord : BitVec 32 := 0xd43a3fe0#32

/-- The address of data page `d0` to `d3`. -/
def dataBase (i : Fin 4) : Nat := 0x70010000 + i.val * pageSize

/-- The layout this module assumes, as the file's `# layout:` header states it. -/
def layoutLine : String :=
  "; ".intercalate
    [ "code 0000000070000000 size 10000 fill d43a3fe0 word-at 0",
      "d0 0000000070010000 size 10000", "d1 0000000070020000 size 10000",
      "d2 0000000070030000 size 10000", "d3 0000000070040000 size 10000",
      "page bytes after the listed ones 00",
      "window 000000006ff00000-0000000070100000 otherwise unmapped" ]

/-- The permissions a line writes as `r-x`, `r--`, `rw-` or `---`. -/
def permissions? : String → Option Permissions
  | "r-x" => some ⟨true, false, true⟩
  | "r--" => some ⟨true, false, false⟩
  | "rw-" => some ⟨true, true, false⟩
  | "---" => some ⟨false, false, false⟩
  | _ => none

/-! ## Hexadecimal -/

/-- A lower-case hexadecimal digit. -/
def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else none

/-- A lower-case hexadecimal numeral of exactly `width` digits. -/
def hex? (width : Nat) (s : String) : Option Nat :=
  if s.length = width then
    s.foldl (fun acc c => do pure (16 * (← acc) + (← hexDigit? c))) (some 0)
  else none

/-- A 64-bit value written as 16 hex digits. -/
def hex64? (s : String) : Option (BitVec 64) := (hex? 16 s).map (BitVec.ofNat 64)

/-- `n` as `width` lower-case hex digits (more if `n` needs more). -/
def hexOf (width n : Nat) : String :=
  let digits := Nat.toDigits 16 n
  String.ofList (List.replicate (width - digits.length) '0' ++ digits)

/-- Bytes written as pairs of hex digits, first byte first. -/
def hexBytes? (s : String) : Option (List Byte) :=
  let rec go : List Char → Option (List Byte)
    | [] => some []
    | hi :: lo :: rest => do
      pure (BitVec.ofNat 8 (16 * (← hexDigit? hi) + (← hexDigit? lo)) :: (← go rest))
    | [_] => none
  go s.toList

/-! ## Vectors -/

/-- The value of a `key=value` token with the given key. -/
def field? (key token : String) : Option String :=
  match token.splitOn "=" with
  | [k, v] => if k = key then some v else none
  | _ => none

/-- PC, SP, NZCV and X0–X30 as a line records them. -/
structure Registers where
  pc : BitVec 64
  sp : BitVec 64
  nzcv : NZCV
  /-- X0 to X30, in order: 31 values. -/
  x : List (BitVec 64)
  deriving DecidableEq, Repr

/-- NZCV written as one hex digit: N is bit 3, Z bit 2, C bit 1, V bit 0. -/
def nzcv? (s : String) : Option NZCV := do
  let n ← hex? 1 s
  pure ⟨n.testBit 3, n.testBit 2, n.testBit 1, n.testBit 0⟩

/-- NZCV as the number of its hex digit. -/
def nzcvNat (f : NZCV) : Nat :=
  8 * f.n.toNat + 4 * f.z.toNat + 2 * f.c.toNat + f.v.toNat

/-- The 34 tokens `pc= sp= nzcv= x0= … x30=`. -/
def registers? (tokens : List String) : Option Registers := do
  match tokens with
  | pc :: sp :: nzcv :: xs =>
    guard (xs.length = 31)
    let x ← ((List.range 31).zip xs).mapM fun (n, t) => do hex64? (← field? s!"x{n}" t)
    pure ⟨← hex64? (← field? "pc" pc), ← hex64? (← field? "sp" sp),
      ← nzcv? (← field? "nzcv" nzcv), x⟩
  | _ => none

/-- A data page of a case: which one, its permissions, and its first bytes. -/
structure Page where
  index : Fin 4
  permissions : Permissions
  bytes : List Byte
  deriving DecidableEq, Repr

/-- One page as `d<i>:<perm>:<hex bytes>`. -/
def page? (s : String) : Option Page := do
  match s.splitOn ":" with
  | [name, perm, bytes] =>
    let index : Fin 4 ← match name with
      | "d0" => some 0 | "d1" => some 1 | "d2" => some 2 | "d3" => some 3 | _ => none
    pure ⟨index, ← permissions? perm, ← hexBytes? bytes⟩
  | _ => none

/-- The `pages=` list: `-`, or pages separated by commas. -/
def pages? (s : String) : Option (List Page) :=
  if s = "-" then some [] else (s.splitOn ",").mapM page?

/-- The `mem=` list: `-`, or `<address>:<byte>` separated by commas. -/
def mem? (s : String) : Option (List (Nat × Byte)) :=
  if s = "-" then some []
  else (s.splitOn ",").mapM fun item =>
    match item.splitOn ":" with
    | [a, b] => do pure (← hex? 16 a, BitVec.ofNat 8 (← hex? 2 b))
    | _ => none

/-- What the CPU did, as the `out` part of a line records it. -/
inductive Observed where
  /-- The instruction completed. `stop` is the signal that stopped the next fetch; `after`
  the registers after the instruction; `mem` the data-page bytes that changed. -/
  | retired (stop : String) (after : Registers) (mem : List (Nat × Byte))
  /-- The instruction itself trapped or faulted. `esr` is the ESR record, if the kernel gave
  one; `fetchOk` is false when the start PC, from the layout alone, is misaligned or not in
  the executable code page. The registers and memory after the fault are never compared. -/
  | fault (signal siCode : String) (addr : BitVec 64) (esr : Option (BitVec 64))
      (fetchOk : Bool) (after : Registers) (mem : List (Nat × Byte))
  /-- No stop within 2 s; `pc` is the PC when the alarm came. -/
  | timeout (pc : BitVec 64)
  deriving DecidableEq, Repr

/-- The `out` part of a line. -/
def observed? : List String → Option Observed
  | "retired" :: stop :: rest => do
    let stop ← field? "stop" stop
    pure (.retired stop (← registers? (rest.take 34)) (← mem? (← field? "mem" (← lastOne rest))))
  | "fault" :: signal :: code :: addr :: esr :: fetch :: rest => do
    let esr ← match ← field? "esr" esr with
      | "none" => some none
      | e => (hex64? e).map some
    let fetchOk ← match ← field? "fetch" fetch with
      | "ok" => some true
      | "bad" => some false
      | _ => none
    pure (.fault signal (← field? "code" code) (← hex64? (← field? "addr" addr)) esr fetchOk
      (← registers? (rest.take 34)) (← mem? (← field? "mem" (← lastOne rest))))
  | ["timeout", pc] => do pure (.timeout (← hex64? (← field? "pc" pc)))
  | _ => none
where
  /-- The 35th token, which must be the last: the `mem=` list after the 34 registers. -/
  lastOne (rest : List String) : Option String :=
    if rest.length = 35 then rest.getLast? else none

/-- One case of the vector file. -/
structure Vector where
  id : String
  /-- The instruction word at offset 0 of the code page. -/
  word : BitVec 32
  /-- The start registers. -/
  start : Registers
  /-- The permissions of the code page. -/
  code : Permissions
  /-- The data pages the case maps. -/
  pages : List Page
  /-- What the CPU did. -/
  observed : Observed
  deriving DecidableEq, Repr

/-- One case line: `<id> in word= <registers> code= pages= out <result>`. A `crash` or
`error` line is not a vector, and neither is any other line. -/
def Vector.parse? (line : String) : Option Vector := do
  match line.splitOn " " with
  | id :: "in" :: word :: rest =>
    let regs := rest.take 34
    match rest.drop 34 with
    | code :: pages :: "out" :: result =>
      pure ⟨id, BitVec.ofNat 32 (← hex? 8 (← field? "word" word)), ← registers? regs,
        ← permissions? (← field? "code" code), ← pages? (← field? "pages" pages),
        ← observed? result⟩
    | _ => none
  | _ => none

/-! ## The start state -/

/-- The bytes of a 32-bit word at an address, least significant first. -/
def wordAt (address : Nat) (word : BitVec 32) : List (Nat × Byte) :=
  (bytesLE 4 word).zipIdx.map fun (b, i) => (address + i, b)

/-- The byte table every case starts from: the code page holding the stop word at every
4-byte offset, offset 0 included, and the four data pages holding zeros. Built once. -/
def baseBytes : ByteMemory :=
  let code := (List.range (pageSize / 4)).flatMap fun i => wordAt (codeBase + 4 * i) stopWord
  let data := (List.finRange 4).flatMap fun i =>
    (List.range pageSize).map fun o => (dataBase i + o, (0 : Byte))
  Std.ExtHashMap.ofList (code ++ data)

/-- The regions of a case: the code page, then each listed data page. -/
def Vector.regions (v : Vector) : List Region :=
  ⟨codeBase, pageSize, v.code⟩ ::
    v.pages.map fun p => ⟨dataBase p.index, pageSize, p.permissions⟩

/-- The start bytes of a case: `baseBytes` with the case word at offset 0 of the code page
and each listed page's bytes at its start. -/
def Vector.bytes (v : Vector) : ByteMemory :=
  let listed := v.pages.flatMap fun p => p.bytes.zipIdx.map fun (b, i) => (dataBase p.index + i, b)
  (baseBytes.insertMany (wordAt codeBase v.word)).insertMany listed

/-- The registers of a line as a register state. -/
def Registers.state (r : Registers) : State where
  regs i := r.x.getD i.val 0
  sp := r.sp
  pc := r.pc
  nzcv := r.nzcv

/-- The start state of a case. -/
def Vector.initial (v : Vector) : MState := ⟨v.start.state, ⟨v.regions, v.bytes⟩⟩

/-! ## Verdicts -/

/-- What the CPU did, on a line where Lean says `unsupported`. -/
inductive NoClaimCause where
  | sigill
  | spAlignment
  | retired
  | timeout
  | dataFault
  | fetchFault
  | trap
  deriving DecidableEq, Repr

/-- The verdict on one case. -/
inductive Verdict where
  /-- Lean gives what the CPU line asks for. -/
  | agree
  /-- Lean says `unsupported`, so the model makes no claim; `cpu` is what the CPU did. -/
  | noClaim (cpu : NoClaimCause)
  /-- Lean gives something else; `detail` says what differs. -/
  | differ (detail : String)
  /-- The CPU line is not one the harness rule produces; `detail` says why. -/
  | harness (detail : String)
  deriving DecidableEq, Repr

/-- The EC field of an ESR, bits 31:26 (Arm ARM D24.2.44). -/
def ec (esr : BitVec 64) : Nat := (esr.extractLsb' 26 6).toNat

/-- The immediate of a BRK word, bits 20:5. -/
def brkImm (word : BitVec 32) : BitVec 16 := word.extractLsb' 5 16

/-- What the CPU did, from a line that passes the `harness` checks; otherwise the reason it
does not. -/
def Vector.cpu (v : Vector) : Except String NoClaimCause :=
  match v.observed with
  | .retired stop .. =>
    if stop = "SIGTRAP" ∨ stop = "SIGSEGV" ∨ stop = "SIGBUS" then .ok .retired
    else .error s!"retired at a stop by {stop}"
  | .fault signal _ _ esr false _ _ =>
    if signal = "SIGTRAP" ∨ signal = "SIGILL" then .error s!"{signal} with fetch=bad"
    else cpuFault signal esr false
  | .fault "SIGILL" _ _ (some _) _ _ _ => .error "SIGILL with an ESR record"
  | .timeout pc =>
    if pc = v.start.pc then .ok .timeout
    else .error s!"timeout pc {hexOf 16 pc.toNat} is not the start PC"
  | .fault "SIGTRAP" _ _ none _ _ _ => .ok .trap
  | .fault "SIGTRAP" _ _ (some esr) _ _ _ =>
    if ec esr ≠ 0x3C then .error s!"SIGTRAP with EC {hexOf 2 (ec esr)}"
    else if esr.extractLsb' 0 16 ≠ brkImm v.word then
      .error s!"SIGTRAP with ISS {hexOf 4 (esr.extractLsb' 0 16).toNat}, \
        BRK immediate {hexOf 4 (brkImm v.word).toNat}"
    else .ok .trap
  | .fault "SIGILL" .. => .ok .sigill
  | .fault signal _ _ esr fetchOk _ _ => cpuFault signal esr fetchOk
where
  /-- A SIGSEGV or SIGBUS line, by its EC; any other signal breaks the rule. -/
  cpuFault (signal : String) (esr : Option (BitVec 64)) (fetchOk : Bool) :
      Except String NoClaimCause :=
    if signal ≠ "SIGSEGV" ∧ signal ≠ "SIGBUS" then .error s!"signal {signal}"
    else match esr with
      | none => .error s!"{signal} without an ESR record"
      | some esr =>
        let c := ec esr
        if c = 0x20 ∨ c = 0x22 then
          if fetchOk then .error s!"{signal} with EC {hexOf 2 c} and fetch=ok"
          else .ok .fetchFault
        else if c = 0x24 ∨ c = 0x26 then
          if !fetchOk then .error s!"{signal} with EC {hexOf 2 c} and fetch=bad"
          else if c = 0x24 then .ok .dataFault else .ok .spAlignment
        else .error s!"{signal} with EC {hexOf 2 c}"

/-- The name of a CPU outcome in a `differ` detail. -/
def NoClaimCause.name : NoClaimCause → String
  | .sigill => "sigill"
  | .spAlignment => "spAlignment"
  | .retired => "retired"
  | .timeout => "timeout"
  | .dataFault => "dataFault"
  | .fetchFault => "fetchFault"
  | .trap => "trap"

/-- The name of a Lean outcome in a `differ` detail. -/
def outcomeName : Outcome → String
  | .retired _ => "retired"
  | .trapped imm => s!"trapped {hexOf 4 imm.toNat}"
  | .fetchFault => "fetchFault"
  | .dataFault => "dataFault"
  | .unsupported w => s!"unsupported {hexOf 8 w.toNat}"

/-- The first of PC, SP, NZCV, X0–X30 where the recorded registers and a Lean state differ,
as `<name>: cpu <value> lean <value>`. -/
def registersDiff (cpu : Registers) (lean : State) : Option String :=
  let fields : List (String × Nat × Nat × Nat) :=
    [("pc", 16, cpu.pc.toNat, lean.pc.toNat), ("sp", 16, cpu.sp.toNat, lean.sp.toNat),
      ("nzcv", 1, nzcvNat cpu.nzcv, nzcvNat lean.nzcv)] ++
    (List.finRange 31).map fun i =>
      (s!"x{i.val}", 16, (cpu.x.getD i.val 0).toNat, (lean.regs i).toNat)
  fields.findSome? fun (name, width, c, l) =>
    if c = l then none else some s!"{name}: cpu {hexOf width c} lean {hexOf width l}"

/-- The lowest address of the code page and the four data pages where two byte tables
differ, as `mem: <address> cpu <byte> lean <byte>` (`none` for a missing byte); just `mem`
if they differ only elsewhere. Only used once the tables are known to differ. -/
def bytesDiff (cpu lean : ByteMemory) : String :=
  let byteText (b : Option Byte) : String := match b with
    | some b => hexOf 2 b.toNat
    | none => "none"
  let pages := codeBase :: (List.finRange 4).map dataBase
  let candidates := pages.flatMap fun base => (List.range pageSize).map (base + ·)
  match (candidates.filter fun a => cpu.get? a ≠ lean.get? a).min? with
  | some a => s!"mem: {hexOf 16 a} cpu {byteText (cpu.get? a)} lean {byteText (lean.get? a)}"
  | none => "mem"

/-- `a == b` for byte tables. Its value is that of `==`; core's `withPtrEq` only returns
`true` at once when `a` and `b` are the same object, as they are when a step wrote no byte.
A full comparison of two tables of five 64 KiB pages takes a sizeable fraction of a second
in the interpreter that runs `#guard`. -/
def bytesEq (a b : ByteMemory) : Bool :=
  withPtrEq a b (fun _ => a == b) fun h => by rw [h]; exact beq_self_eq_true b

/-- The first difference between the state the CPU line asks for and Lean's state, in the
order registers, regions, bytes; `none` if there is none. -/
def stateDiff (cpu : Registers) (regions : List Region) (bytes : ByteMemory)
    (lean : MState) : Option String :=
  match registersDiff cpu lean.core with
  | some d => some d
  | none =>
    if lean.memory.regions ≠ regions then some "regions"
    else if bytesEq lean.memory.bytes bytes then none
    else some (bytesDiff bytes lean.memory.bytes)

/-- The verdict on one case (see the module documentation for the rule). -/
def Vector.verdict (v : Vector) : Verdict :=
  match v.cpu with
  | .error detail => .harness detail
  | .ok cpu =>
    let start := v.initial
    let lean := start.step
    let mismatch := Verdict.differ s!"cpu {cpu.name}, lean {outcomeName lean}"
    match lean, cpu, v.observed with
    | .unsupported _, _, _ => .noClaim cpu
    | .retired m, .retired, .retired _ after mem =>
      match stateDiff after start.memory.regions (start.memory.bytes.insertMany mem) m with
      | some d => .differ d
      | none => .agree
    | .retired m, .timeout, _ =>
      match stateDiff v.start start.memory.regions start.memory.bytes m with
      | some d => .differ d
      | none => .agree
    | .trapped imm, .trap, _ =>
      if imm = brkImm v.word then .agree
      else .differ s!"brk: cpu {hexOf 4 (brkImm v.word).toNat} lean {hexOf 4 imm.toNat}"
    | .fetchFault, .fetchFault, _ => .agree
    | .dataFault, .dataFault, _ => .agree
    | _, _, _ => mismatch

/-! ## The report -/

/-- The verdicts of a vector file. -/
structure Report where
  /-- The `# key: value` lines, in file order. -/
  header : List (String × String)
  /-- The lines that are neither a header or comment line nor a vector. -/
  unparsed : List String
  /-- The ids of the vectors, in file order. -/
  ids : List String
  /-- How many vectors agree. -/
  agree : Nat
  /-- The vectors where Lean says `unsupported`, with what the CPU did. -/
  noClaim : List (String × NoClaimCause)
  /-- The vectors where Lean and the CPU differ, with what differs. -/
  differ : List (String × String)
  /-- The vectors whose CPU line breaks the harness rule, with why. -/
  harness : List (String × String)
  deriving BEq, Repr

/-- The `# key: value` lines of a vector file, split at the first `: `. A `#` line without
`: ` is a comment (the file's first line is one). -/
def header (raw : String) : List (String × String) :=
  (raw.splitOn "\n").filterMap fun line =>
    match line.splitOn ": " with
    | key :: value :: more =>
      if key.startsWith "# " then some (String.ofList (key.toList.drop 2), ": ".intercalate
        (value :: more))
      else none
    | _ => none

/-- Read a vector file and give the verdict on every vector. -/
def report (raw : String) : Report :=
  let lines := (raw.splitOn "\n").filter fun l => l ≠ "" ∧ !l.startsWith "#"
  let step (r : Report) (line : String) : Report :=
    match Vector.parse? line with
    | none => { r with unparsed := r.unparsed ++ [line] }
    | some v =>
      let r := { r with ids := r.ids ++ [v.id] }
      match v.verdict with
      | .agree => { r with agree := r.agree + 1 }
      | .noClaim c => { r with noClaim := r.noClaim ++ [(v.id, c)] }
      | .differ d => { r with differ := r.differ ++ [(v.id, d)] }
      | .harness d => { r with harness := r.harness ++ [(v.id, d)] }
  lines.foldl step ⟨header raw, [], [], 0, [], [], []⟩

/-! ## What the native file gives -/

/-- The `differ` lines of the native file that are understood: (id, detail, reason). Both
are the top byte of an address. Linux runs EL0 with `TCR_EL1.TBI0 = 1` (Arm ARM D24.2.193,
p. D24-9917): "the top eight bits of the VA are ignored for the purposes of address
translation" (Arm ARM D8.8, p. D8-7810), and a branch target goes through
`AArch64_BranchAddr` (`shared_pseudocode.xml:41104-41117`), which removes them when
`AddrTop` (`:41202-41216`) gives 55. The model assumes address tagging off
(`Silmaril.Machine.AArch64.Step.Defs`, "Address tagging off"). This is not a claim about
Arm: it records where the model's assumption and the CPU's setting part. -/
def explained : List (String × String × String) :=
  [ ("ret-tagged", "pc: cpu 0000000070000010 lean 0100000070000010",
      "RET to X30 = 0x0100000070000010: the CPU drops the tag (top byte ignore, TBI0) and \
      branches to 0x70000010; the model, with tagging off, puts the whole value in the PC"),
    ("ldr-tagged", "cpu retired, lean dataFault",
      "LDR through a base with tag 0x01: the CPU ignores the top byte (TBI0) and loads from \
      d0; the model, with tagging off, reads at the tagged address, which no page maps") ]

/-- The `noClaim` lines of the native file: Lean says `unsupported`, and what the CPU did. -/
def expectedNoClaim : List (String × NoClaimCause) :=
  [ ("ldr-sp-misaligned", .spAlignment),
    ("str-sp-misaligned", .spAlignment),
    ("udf", .sigill),
    ("litmus-outcome-sep-unsupported", .retired),
    ("ldrb-sp-misaligned", .spAlignment),
    ("str-w-sp-misaligned", .spAlignment),
    ("ldr-sp-pre-base-misaligned", .spAlignment),
    ("movz-w-hw2", .sigill),
    ("simd-add", .retired),
    ("adds-imm", .retired),
    ("ldrb-wb-overlap", .sigill),
    ("rsv-add-shift-ror", .sigill),
    ("rsv-add-w-imm6-32", .sigill),
    ("rsv-orr-w-imm6-32", .sigill),
    ("rsv-condsel-s1", .sigill),
    ("rsv-condsel-op2-10", .sigill),
    ("rsv-ret-op4", .sigill),
    ("rsv-brk-ll01", .sigill),
    ("hlt", .sigill),
    ("bc-cond", .sigill),
    ("nm-movk", .retired),
    ("nm-and", .retired),
    ("nm-ldur", .retired),
    ("nm-br", .retired),
    ("ldr-wb-overlap", .sigill),
    ("str-wb-overlap", .sigill) ]

/-- How many lines of the native file agree. -/
def expectedAgree : Nat := 273

end Silmaril.Machine.AArch64.Difftest
