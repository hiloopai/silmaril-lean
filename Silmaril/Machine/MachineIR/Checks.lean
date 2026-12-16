module

import Silmaril.Machine.MachineIR.Profiles.Validate
import Silmaril.Machine.MachineIR.External.Thms
import Silmaril.Machine.MachineIR.Dispatch.Thms
import Silmaril.Machine.MachineIR.Typed.Thms
import Silmaril.Machine.Allocation.Thms
import Silmaril.Machine.SQLite.Allocator.Defs
meta import Silmaril.Machine.MachineIR.Typed.Packets
meta import Silmaril.Machine.MachineIR.Dispatch.Defs
meta import Silmaril.Machine.MachineIR.Profiles.Validate
meta import Silmaril.Machine.MachineIR.External.Defs

/-! Kernel rejection checks and executable regressions on concrete states.
The latter are deliberately separate from the universal theorems. -/

namespace Silmaril.Machine.MachineIR.Checks
open Silmaril.X86 (Byte Word Reg)
open Silmaril.Process (Memory)

example : compile [] = none := by decide +kernel
example : compile [0xf2, 0x0f, 0x10, 0x05, 1] = none := by decide +kernel
example : compile [0xc3, 0xc3] = none := by decide +kernel
example : compile [0x0f, 0x05] = none := by decide +kernel
example : validate [0xe9, 0x4a, 0xa5, 0xff, 0xff] SQLite.mutexEnter.op = false := by decide +kernel
example : wellFormed [(0, SQLite.mutexEnter), (4, SQLite.mutexEnter)] = false := by decide +kernel
example : Scope.block { stmts := [.load 4 (.v 0)], regs := [], flags := .entry, rip := .v 0 } =
    false := by decide +kernel

-- Dropping the flag write along with the self-XOR changes the branch semantics.
example : Rewrite.check SQLite.clearEax (.bir {
    stmts := [], regs := [(.rax, .imm 0)], flags := .entry, rip := .add .rip (.imm 2) }) =
    false := by decide +kernel

/-- Minimal executable mappings for the example. The stack is aligned at
entry and returns to 0x6000. Address zero is unmapped. -/
private def mapped (code : List Byte) (pc : Word) (ptr : Word) : State :=
  let m : Memory := ⟨[⟨pc.toNat, code.length, ⟨true, true, true⟩⟩,
    ⟨0x8008, 8, ⟨true, true, false⟩⟩, ⟨0x4000, 88, ⟨true, true, false⟩⟩], ∅⟩
  let m := (m.writeBytes pc.toNat code).getD m
  let m := (m.writeBytes 0x8008 [0, 0x60, 0, 0, 0, 0, 0, 0]).getD m
  let m := (m.writeBytes 0x4018 [0x78, 0x56, 0x34, 0x92]).getD m
  let regs : Reg → Word := fun r => if r = .rdi then ptr else if r = .rsp then 0x8008 else 0
  let core : Silmaril.X86.State := { regs, rip := pc, flags := ⟨none, none, none, none, none, none⟩ }
  ⟨⟨core, fun _ => 0, .reset⟩, m⟩

private def fixture (ptr : Word) : State :=
  mapped (Leaves.bytes SQLite.lengthTest) 0x10060 ptr

private def executeLength (n : Nat) (s : State) : Except Refusal (Except Stop (Word × Word × Word)) :=
  (run (checkedStep (lookup SQLite.lengthTest)) n s).map fun out =>
    out.map fun t => (t.cpu.core.read .rax, t.cpu.core.read .rsp, t.cpu.core.rip)

#guard executeLength 4 (fixture 0) == .ok (.ok (0, 0x8010, 0x6000))
#guard executeLength 5 (fixture 0x4000) == .ok (.ok (0x92345678, 0x8010, 0x6000))
#guard executeLength 5 (fixture 1) == .ok (.error .memory)
#guard executeLength 5 (fixture 0) == .error .noEntry
#guard
  let s := fixture 0
  let m := (s.memory.writeBytes 0x10066 [4]).getD s.memory
  executeLength 4 { s with memory := m } == .error .changed

private def check (bytes : List Byte) (s : State) (test : State → Bool) : Bool :=
  match compile bytes with
  | none => false
  | some op => match op.eval s with
    | .ok t => test t
    | .error _ => false

private def vectors (x y : BitVec 128) : State :=
  let s := fixture 0
  { s with cpu := (s.cpu.writeX .xmm0 x).writeX .xmm1 y }

-- A synthetic mixed-lane test using real SQLite instruction encodings.
-- The input includes an exact 2.0 in XMM1. PXOR clears the old contents
-- of XMM0 before ADDSD. RET reads the saved return slot.
private def mixed (changed : Bool) : Option Bool := do
  let slices := [[0x31, 0xc0], [0xf6, 0xd8], [0x66, 0x0f, 0xef, 0xc0],
    [0xf2, 0x0f, 0x58, 0xc1], [0xc3]]
  let t ← assemble 0x10060 slices
  let s := mapped slices.flatten 0x10060 0
  let cpu := (s.cpu.writeX .xmm0 0xffffffffffffffff).writeX .xmm1 0x4000000000000000
  let m ← if changed then s.memory.writeBytes 0x1006b [0xc2] else some s.memory
  match run (Dispatch.step t) 5 ⟨cpu, m⟩ with
  | .ok (.ok r) =>
    return !changed && r.cpu.core.rip == 0x6000 && r.cpu.core.read .rax == 0 &&
      r.cpu.readX .xmm0 == 0x4000000000000000
  | .error .changed => return changed
  | _ => none

#guard mixed false == some true
#guard mixed true == some true

example : (Dispatch.fromBytes [0xf2, 0x0f]).isNone = true := by decide +kernel
example (d : X86.XReg) (src : X86.Features.SsePacked.Src) (n : Nat) (s : State) :
    Rewrite.select [Dispatch.backend] (.prim (.packed (.approx .rcpps d src)) n) s =
      .error .outsideModel := rfl

-- ADDSD (0x12c54), UCOMISD (0x11c32), PADDD (0x25f12).
#guard check [0xf2, 0x0f, 0x58, 0xc1] (vectors 0xabcd3ff0000000000000 0x4000000000000000)
  fun t => t.cpu.readX .xmm0 == 0xabcd4008000000000000

#guard check [0x66, 0x0f, 0x2e, 0xc1] (vectors 0x7ff8000000000001 0) fun t =>
  let f := t.cpu.core.flags
  f.carry == some true && f.parity == some true && f.zero == some true

#guard check [0x66, 0x0f, 0xfe, 0xc1] (vectors 0x12ffffffff 1)
  fun t => t.cpu.readX .xmm0 == 0x1200000000

-- Negative RIP displacement to the saved slot. MOVSD clears the high lane.
#guard
  let s := vectors 0xffffffffffffffffffffffffffffffff 0
  check [0xf2, 0x0f, 0x10, 0x05, 0xa0, 0x7f, 0xff, 0xff] s fun t =>
    t.cpu.readX .xmm0 == 0x6000 && t.cpu.core.read .rax == 0 && t.cpu.core.rip == 0x10068

-- NEG AL and MOVSX DX, byte [RSI]. Upper bits survive both narrow writes.
#guard
  let s := fixture 0
  check [0xf6, 0xd8] { s with cpu := s.cpu.writeGpr .rax 0x1280 } fun t =>
    t.cpu.core.read .rax == 0x1280 && t.cpu.core.flags.overflow == some true
#guard
  let s := fixture 0
  check [0x66, 0x0f, 0xbe, 0x16] { s with cpu := (s.cpu.writeGpr .rsi 0x401b).writeGpr .rdx 0xab0000 }
    fun t => t.cpu.core.read .rdx == 0xabff92

-- CMOVNE BP, word [RSP+0x22] still faults when ZF is set.
#guard
  let s := fixture 0
  let c := { s.cpu.core with flags := { s.cpu.core.flags with zero := some true } }
  let op := compile [0x66, 0x0f, 0x45, 0x6c, 0x24, 0x22]
  op.any fun f => match f.eval { s with cpu := { s.cpu with core := c } } with
    | .error .memory => true
    | _ => false

/-- Whole-leaf validators compare the shared SSA body with the
independently fetched machine, without an assumed successful run. -/
private def grants : Silmaril.SSA.SimpleProfiles.Grants :=
  ⟨[⟨0x4018, 8⟩], [⟨0x4000, 64⟩, ⟨0x8008, 8⟩, ⟨0x120b0, 10⟩]⟩

#guard (Profiles.version? (mapped (Leaves.bytes Leaves.versionTable) 0x13820 0)).isSome
#guard (Profiles.version? (mapped [0xb8, 0xb0, 0x99, 0x2e, 0, 0xc3] 0x13820 0)).isNone
#guard ((Profiles.length? (fixture 0) ⟨[], []⟩).map (·.val)) == some (0x6000, 0)
#guard ((Profiles.length? (fixture 0x4000) grants).map (·.val)) == some (0x6000, 0x92345678)
#guard (Profiles.length? (fixture 0x4000) ⟨[], []⟩).isNone

private def journal (out : Word) : State :=
  let s := mapped (Leaves.bytes Leaves.sizeTable) 0x120b0 0x4000
  let m := (s.memory.writeBytes 0x401c [1, 2, 3, 4]).getD s.memory
  ⟨s.cpu.writeGpr .rsi out, m⟩

-- Shift the source by one byte, overwriting part of it. The raw machine
-- allows this unaligned write. Such a write needs separate C justification.
#guard ((Profiles.size? (journal 0x4019) grants).map (·.val)) == some (0x6000, 0x0403020192345678)
#guard
  match run (checkedStep (lookup Leaves.sizeTable)) 4 (journal 0x4019) with
  | .ok (.ok t) => t.cpu.core.rip == 0x6000 && t.cpu.core.read .rax == 0 &&
      Silmaril.X86.Ext.loadN t.memory 0x4019 8 == some 0x0403020192345678
  | _ => false

#guard (Profiles.size? (journal 0x8008) grants).isNone
#guard (Profiles.size? (journal 0x120b0) grants).isNone
#guard (Profiles.size? (journal 0x4020) { grants with writes := [] }).isNone

section
open Typed
open Silmaril.SSA.SQLite.CallsABI.Nominal (Body Block)

-- Matching ABI bits cannot compensate for a missing intermediate sort,
-- a different pointee, or a plausible but incorrect field offset.
private def noI64 : Body :=
  { Leaf.size.required with types := Leaf.size.required.types.erase .i64 }
example : noI64.WF ∧ ¬ Fits .size noI64 Leaf.size.layouts := by decide +kernel

private def wrongLock : Body :=
  { Leaf.enter.required with calls := [Silmaril.SSA.SQLite.CallsABI.Nominal.Examples.wrong] }
example : wrongLock.eraseEnv = Leaf.enter.required.eraseEnv ∧
    ¬ Fits .enter wrongLock Leaf.enter.layouts := by decide +kernel
example : ¬ Fits .length Leaf.length.required
    [⟨"sqlite3_str", ⟨32, 8⟩, [⟨"nChar", 16, .scalar .i32⟩]⟩] := by decide +kernel

private def admitted (f : Leaf) (s : State) (o : Objects) : Bool :=
  (recover? f f.required f.layouts s o).isSome

private def emptyObjects : Objects where
  os := ⟨fun _ => none, fun _ _ => none⟩
  space _ := 0
  origin _ := none
  asJournal _ := false
  read _ _ := false
  write _ _ := false

private def views (tags : List String) (size : Nat) : Objects :=
  let block : Block := ⟨0x4000, size⟩
  { emptyObjects with
    os := ⟨fun id => if id = 3 then some block else none,
      fun tag _ => if tag ∈ tags then some ⟨tag, 0, ⟨3, 0⟩, block, size⟩ else none⟩
    origin := fun r => if r = .rdi then some (3, 0) else none
    read := fun _ _ => true
    write := fun _ _ => true }

private def str := views ["sqlite3_str"] 32
#guard admitted .version (mapped (Leaves.bytes Leaves.versionTable) 0x13820 0) emptyObjects
#guard admitted .length (fixture 0) emptyObjects
#guard !admitted .length (fixture 0) str
#guard admitted .length (fixture 0x4000) str
#guard !admitted .length (fixture 0x4000) { str with origin := fun _ => some (2, 0) }
#guard !admitted .length (fixture 0x4000) { str with space := fun _ => 1 }
#guard !admitted .length (fixture 0x4000) { str with read := fun _ _ => false }

private def lockEntry := mapped SQLite.mutexEnter.bytes 0x15590 0x4000
#guard admitted .enter lockEntry (views ["sqlite3_mutex", "pthread_mutex_t"] 40)
#guard !admitted .enter lockEntry (views ["sqlite3_mutex"] 40)

private def fileObjects (outId off : Nat) : Objects :=
  let o := views ["sqlite3_file", "MemJournal"] 80
  let block : Block := if outId = 3 then ⟨0x4000, 80⟩ else ⟨0x4000 + off, 8⟩
  let offset := if outId = 3 then off else 0
  { o with
    os := ⟨fun id => if id = outId then some block else o.os.live id,
      fun tag p => if tag = "sqlite_int64" then some ⟨tag, 0, ⟨outId, offset⟩, block, 8⟩
                   else o.os.origin tag p⟩
    origin := fun r => if r = .rsi then some (outId, offset) else o.origin r
    asJournal := fun loc => loc.allocation == 3 && loc.offset == 0 }

-- Same bytes, same register values. Only the first allocation assignment is consistent.
#guard admitted .size (journal 0x4018) (fileObjects 3 24)
#guard !admitted .size (journal 0x4018) (fileObjects 4 24)
#guard admitted .size (journal 0x4050) (fileObjects 4 80)
#guard !admitted .size (journal 0x4019) (fileObjects 3 25)
#guard !admitted .size (journal 0x4018) { fileObjects 3 24 with asJournal := fun _ => false }
#guard !admitted .size (journal 0x4018) { fileObjects 3 24 with write := fun _ _ => false }
#guard
  let o := fileObjects 3 24
  let os := { o.os with origin := fun tag p => if tag = "sqlite3_file" then none else o.os.origin tag p }
  !admitted .size (journal 0x4018) { o with os }

-- Synthetic void packets backed by the same allocations and field grants.
private def snapshot (f : Leaf) (s : State) (o : Objects) : Snapshot where
  ctx.live space id := if space = 0 then o.os.live id else none
  ctx.objectAt space x tag ext :=
    (o.os.live x.allocation).any fun block =>
      (o.os.origin tag (x.pointer block tag).bits).any fun a =>
        a.space == space && a.tag == tag && decide (ext.size ≤ a.capacity) &&
          a.loc.allocation == x.allocation && a.loc.offset == x.offset
  ctx.readable _ := o.read
  ctx.writable _ := o.write
  asJournal := o.asJournal
  packets r := do
    let (_, spec) ← f.bindings.find? (fun a => a.1 == r)
    let origin := (o.origin r).map (fun (id, off) => Silmaril.SSA.SQLite.CallsABI.Nominal.Location.mk id off)
    return ⟨s.cpu.core.read r, origin, spec⟩

private def erased (f : Leaf) (s : State) (u : Snapshot) (i1 := true) : Bool :=
  (fromVoid? f ⟨f.required, f.layouts, i1⟩ s u).isSome

private def stringArg := snapshot .length (fixture 0x4000) str
#guard erased .length (fixture 0) (snapshot .length (fixture 0) emptyObjects)
#guard erased .length (fixture 0x4000) stringArg
#guard !erased .length (fixture 0x4000) stringArg false
#guard !erased .length (fixture 0) stringArg
#guard !erased .length (fixture 0x4000) { stringArg with packets := fun _ => none }
#guard !erased .length (fixture 0x4000) { stringArg with
  packets := fun r => (stringArg.packets r).map fun p => { p with metadata.tag := "void" } }
#guard erased .enter lockEntry (snapshot .enter lockEntry (views ["sqlite3_mutex", "pthread_mutex_t"] 40))
#guard !erased .enter lockEntry (snapshot .enter lockEntry (views ["sqlite3_mutex"] 40))
private def fileArgs := snapshot .size (journal 0x4018) (fileObjects 3 24)
#guard erased .size (journal 0x4018) fileArgs
#guard !erased .size (journal 0x4018) { fileArgs with asJournal := fun _ => false }
#guard !erased .size (journal 0x4018) { fileArgs with ctx.writable := fun _ _ _ => false }
end

open Silmaril.SSA.SQLite.CallsABI (Admits pthreadMutexLock)
example : Profiles.prototype .lock = pthreadMutexLock := rfl
example : ¬Admits [pthreadMutexLock] (Profiles.prototype .unlock) := by decide +kernel
example : ¬Admits [Profiles.prototype .malloc]
    { (Profiles.prototype .malloc) with sig := ⟨[.ptr], some .ptr⟩ } := by decide +kernel

open External

private def locks : Option Bool := do
  let m : Mutex := { name := 7, recursive := true }
  let (.acquire 7, m) ← m.take 0 | none
  let (.recurse 7, m) ← m.take 0 | none
  guard ((m.take 2).isNone && (m.give 2).isNone)
  let (.unwind 7, m) ← m.give 0 | none
  guard (m.take 2).isNone
  let (.release 7, m) ← m.give 0 | none
  return (m.take 2).isSome
#guard locks == some true

private def threads : Option Bool := do
  let (.fork 1 _ _, w) ← World.fork {} 98 0x1100 0x4000 | none
  guard (w.join 0 98 none).isNone
  let (.stop 1 _, w) ← w.finish 98 1 9 | none
  guard ((w.join 0 98 (some 8)).isNone && (w.actor (some 98)).isNone)
  let (.join 1 _, w) ← w.join 0 98 (some 9) | none
  let (.fork 2 _ _, w) ← w.fork 98 0x1200 0 | none
  return (w.finish 98 1 9).isNone
#guard threads == some true

-- Attach any SQLite object history to the neutral grant. The tables, call
-- and reply are unchanged, with the same bound on positive requests.
example : requestCeiling = Silmaril.Machine.SQLite.Allocator.maxAllocationSize := rfl

example {h : Heap} (g : Grant h) (objects : Silmaril.Machine.SQLite.GlobalState.StateHistory Nat) :
    Silmaril.Machine.SQLite.Allocator.Step scope g.call
      (h.history.reframe objects) g.reply (g.after.history.reframe objects) :=
  g.step.reframe objects

example {before after : Silmaril.Machine.SQLite.Allocator.State Nat Nat (fun _ => Unit) Unit Unit}
    {c : Allocation.Call Nat} {r : Allocation.Reply Nat} :
    Silmaril.Machine.SQLite.Allocator.Step scope c before r after ↔
      after.objectHistory = before.objectHistory ∧
      Allocation.Step scope c (Allocation.State.reframe before ()) r (Allocation.State.reframe after ()) :=
  Allocation.reframe_iff ()

private def allocs : Option Bool := do
  let first ← malloc {} 1 32 0x4000
  guard (malloc first.after 2 8 0x4010).isNone
  let failed ← realloc first.after 2 0x4000 72 0
  let moved ← realloc failed.after 3 0x4000 72 0x5000
  guard (free moved.after 0x4000).isNone
  let freed ← free moved.after 0x5000
  guard ((free freed.after 0x5000).isNone && (malloc freed.after 1 8 0x4000).isNone)
  let reused ← malloc freed.after 4 8 0x4000
  return reused.reply == .pointer (some 4)
#guard allocs == some true

/-- A completed call witness for the monitor. The proof obligations about
the callee itself and its private frame are deliberately separate. -/
private def lockReturn : Option Bool := do
  let a := fixture 0x4000
  let a := { a with cpu := { a.cpu with core := { a.cpu.core with rip := 0xfae0 } } }
  let cpu := a.cpu.writeGpr .rsp 0x8010
  let b := { a with cpu := { cpu with core := { cpu.core with rip := 0x6000 } } }
  let (_, w) ← World.newlock {} 0x4000 false
  let (_, 0, .acquire 1, _) ← admit (fun pc => plt.lookup pc) none w a b | none
  let bad := { b with cpu := b.cpu.writeGpr .rbx 1 }
  return (admit (fun pc => plt.lookup pc) none w a bad).isNone
#guard lockReturn == some true

end Silmaril.Machine.MachineIR.Checks
