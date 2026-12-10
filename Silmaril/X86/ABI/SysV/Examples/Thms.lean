module

import Silmaril.X86.ABI.SysV.Thms
meta import Silmaril.X86.ABI.SysV.Defs

/-! Executable regressions on the public headers. The examples at the end
are kernel-checked applications of the general theorems. -/

namespace Silmaril.X86.ABI.SysV.Examples
open Silmaril.Machine.SystemV.Abi

def char : Ty := .scalar (.integer .char .unsigned)
def long : Ty := .scalar (.integer .long .signed)
def float : Ty := .scalar (.floating .binary32)
def ld : Ty := .scalar (.floating .x87)
def mixed : Ty := .struct [.double, .int]
def big : Ty := .struct [long, long, long]
def layout (t : Ty) := t.layout.toOption.map (·.object)
def classes (t : Ty) := (layout t).map (·.classes)
def offsets (t : Ty) := t.layout.toOption.map (·.offsets)

#guard layout (.scalar (.integer .int128 .signed)) == some ⟨16, 16, [.integer, .integer]⟩
#guard layout (.scalar (.bitInt 65 .unsigned)) == some ⟨16, 8, [.integer, .integer]⟩
#guard layout (.scalar (.bitInt 129 .signed)) == some ⟨24, 8, [.memory]⟩
#guard (layout (.scalar (.bitInt 1 .signed))).isNone
#guard classes (.scalar (.floating .bfloat16)) == some [.sse]
#guard classes (.scalar (.floating .decimal128)) == some [.sse, .sseUp]
#guard classes (.complex .binary32) == some [.sse]
#guard classes (.complex .binary64) == some [.sse, .sse]
#guard classes (.complex .binary128) == some [.memory]
#guard classes (.complex .x87) == some [.complexX87]
#guard classes (.union [ld, .pointer]) == some [.memory]
#guard classes (.union [.vector 16, .pointer]) == some [.integer, .sse]
#guard classes (.struct [.vector 32]) == some [.sse, .sseUp, .sseUp, .sseUp]
#guard classes (.array .double 3) == some [.memory]
#guard layout (.array float 4) == some ⟨16, 4, [.sse, .sse]⟩
#guard (Ty.variableAlignment (.array float 4)).toOption == some 16
#guard (Ty.variableAlignment (.array char 1) true).toOption == some 16
#guard layout (.struct [char, long] { packed := true }) == some ⟨9, 1, [.memory]⟩
#guard layout (.struct [char, long]) == some ⟨16, 8, [.integer, .integer]⟩
-- A child starts at byte four. Its first INTEGER must not leak into slot one.
#guard classes (.struct [float, .struct [.int, float]]) == some [.integer, .sse]
#guard classes (.struct [char, .struct [long] { packed := true }]) == some [.memory]
#guard (layout (.vector 24)).isNone
#guard (layout (.struct [long] { alignment := 3 })).isNone

def fields : Members :=
  .bits .int .unsigned 3 true (.bits .int .signed 5 true
    (.bits .long .unsigned 0 false (.member char .nil)))

#guard offsets (.record .struct {} fields) == some [0, 3, 64, 64]
#guard layout (.record .struct {} fields) == some ⟨12, 4, [.integer, .integer]⟩
#guard (layout (.record .struct {} (.bits .int .unsigned 33 true .nil))).isNone
#guard (layout (.record .struct {} (.bits .int .unsigned 0 true .nil))).isNone
#guard bitOffset false 62 32 4 == 64
#guard bitOffset true 62 32 4 == 62

def packedBits : Ty := .record .struct { packed := true }
  (.bits .long .unsigned 62 true (.bits .int .signed 4 true .nil))

#guard layout packedBits == some ⟨9, 1, [.integer, .integer]⟩
#guard offsets packedBits == some [0, 62]

def boolShape := (Ty.scalar .boolean).shape
#guard (boolShape.decode () (.bits 64 0xff01)).isSome
#guard (boolShape.decode () (.bits 64 2)).isNone
#guard (boolShape.decode () (.bits 1 1)).isNone
#guard ((Ty.scalar (.bitInt 10 .signed)).shape.encode (BitVec.ofNat 10 5)).mask == 1023

def unionType := Ty.union [char, long]
def activeByte : unionType.Value := Sum.inl (BitVec.ofNat 8 12)
#guard (unionType.shape.encode activeByte).mask == 255
#guard decide ((unionType.shape.encode activeByte).Matches (.bits 64 0xfe0c))

def fixed : Signature := { named := [.pointer, mixed], result := some mixed }
def fixedPlan := (fixed.plan).toOption
#guard fixedPlan.bind (fun p => p.argumentRanges.toOption) ==
  some [[⟨0, 8, .register (.gp .rdi)⟩],
    [⟨0, 8, .register (.vector 0 0)⟩, ⟨8, 8, .register (.gp .rsi)⟩]]
#guard fixedPlan.map (·.result) == some (.direct [⟨0, 8, .vector 0 0⟩, ⟨8, 8, .gp .rax⟩])
#guard (vaStart fixed 2048 4096).isNone
#guard (({ fixed with result := some (.complex .x87) }.plan).toOption.map Plan.result) ==
  some (.direct [⟨0, 10, .x87 0⟩, ⟨16, 10, .x87 1⟩])

def value : mixed.Value := (BitVec.ofNat 64 0x4000000000000000, BitVec.ofNat 32 37, ())
def args : Arguments fixed := ⟨(BitVec.ofNat 64 0xdead, value, ()), ()⟩
def result : ReturnValue fixed := ⟨value⟩
#guard args.ranges.toOption.map (fun rs => rs.flatten.length) == some 3
#guard result.ranges.toOption.map (fun rs => rs.map (fun x => x.2.mask)) ==
  some [2^64 - 1, 2^32 - 1]

def hidden : Signature :=
  { named := List.replicate 6 long, result := some big, mode := .variadic [mixed, .double] }
def hiddenPlan := (hidden.plan 1024).toOption
#guard hiddenPlan.map (·.start) == some ⟨6, 0, 1032⟩
#guard hiddenPlan.map (fun p => p.extras.map (·.place)) ==
  some [.stack 1032, .registers 6 0]
#guard hiddenPlan.map (·.stackSize) == some 32
#guard hiddenPlan.bind (fun p => (p.resultRanges (some 512)).toOption) ==
  some [⟨0, 24, .memory 512⟩]
#guard hiddenPlan.map (·.echoRanges) == some [⟨0, 8, .register (.gp .rax)⟩]
#guard ((vaStart hidden 1024 4096).bind (·.live)) == some ⟨48, 48, 1032, 4096⟩

def exhausted : Signature :=
  { named := List.replicate 8 .double, mode := .variadic [mixed, .pointer, .double] }
#guard (exhausted.plan.toOption.map fun p => p.extras.map (·.place)) ==
  some [.stack 0, .registers 0 8, .stack 16]
#guard ((vaStart exhausted 1024 4096).bind (·.live)) == some ⟨0, 176, 1024, 4096⟩

def wide : Signature :=
  { named := [.int, .double, .vector 32, .vector 64], profile := ⟨.avx512⟩
    mode := .variadic [.int, ld, .vector 32, .vector 64, .double] }

#guard wide.plan.toOption.map (fun p => p.extras.map (·.place)) ==
  some [.registers 1 3, .stack 0, .stack 32, .stack 64, .registers 2 3]
#guard wide.plan.toOption.map (fun p => (p.stackAlign, p.stackSize)) == some (64, 128)
#guard wide.plan.toOption.map (fun p => [3, 4, 8, 9].map (fun n => decide (p.allowsAL n))) ==
  some [false, true, true, false]
#guard ({ wide with profile := ⟨.avx⟩ }.plan.toOption).isNone
#guard ({ wide with mode := .variadic [float] }.plan.toOption).isNone
#guard ({ wide with mode := .variadic [char] }.plan.toOption).isNone
#guard ({ wide with mode := .variadic [float.promote, char.promote] }.plan.toOption).isSome
#guard Ty.promote (.complex .binary32) == .complex .binary32
#guard Ty.promote (.scalar (.floating .binary16)) == .scalar (.floating .binary16)
#guard Ty.promote (.scalar (.bitInt 7 .signed)) == .scalar (.bitInt 7 .signed)
#guard Ty.promote (.array long 3) == .pointer

def alignedSig : Signature :=
  { named := List.replicate 7 long,
    mode := .variadic [.struct [.int] { alignment := 512 }, .pointer] }
#guard alignedSig.plan.toOption.map (fun p => (p.stackAlign, p.stackSize)) == some (512, 1536)
#guard alignedSig.plan.toOption.map (fun p => p.extras.map (·.place)) ==
  some [.stack 512, .stack 1024]

-- __int128 can straddle two GP save slots starting at an odd index.
-- SSEUP uses the upper eight bytes of a single XMM slot.
def pairSig : Signature :=
  { named := [.int], mode := .variadic [.scalar (.integer .int128 .signed), .vector 16] }
def pairRanges : Option (List Range × List Range) := do
  let h : VaHandle [.scalar (.integer .int128 .signed), .vector 16] ← vaStart pairSig 2048 4096
  let (_, next) ← vaLocate h
  return (← vaRanges h, ← vaRanges next)

#guard pairRanges == some
  ([⟨0, 8, .memory 4104⟩, ⟨8, 8, .memory 4112⟩],
   [⟨0, 8, .memory 4144⟩, ⟨8, 8, .memory 4152⟩])

-- Save area +8 contains RSI, +48 contains XMM0. The high 32 bits of
-- RSI are padding. No memory is mapped at the pointer argument.
def state : Ffi.State where
  machine :=
    { core := { regs := fun r => if r == .rdi then 0xdead else 0
                rip := 0, flags := ⟨none, none, none, none, none, none⟩ }
      memory := ⟨[⟨4096, 256, ⟨true, true, false⟩⟩], ∅⟩ }
  vectors := fun _ => 0
  x87 := fun _ => 0
  direction := false
  x87Mode := true
  mxcsr := 0
  x87Control := 0
  fsBase := 0

def prologue : Option Ffi.State := do
  let m ← state.machine.memory.writeBytes 4104 [37, 0, 0, 0, 0xff, 0xff, 0xff, 0xff]
  let m ← m.writeBytes 4144 [0, 0, 0, 0, 0, 0, 0, 0x40]
  return { state with machine := { state.machine with memory := m } }

def variadicSig : Signature := { named := [.pointer], mode := .variadic [mixed] }
def handle : Option (VaHandle [mixed]) := vaStart variadicSig 2048 4096
def tags : mixed.shape.Tags := ((), (), ())

#guard (state.machine.memory.readBytes 0xdead 1).isNone
#guard readState state ⟨0, 8, .register (.gp .rdi)⟩ == some 0xdead
#guard handle.bind vaRanges == some [⟨0, 8, .memory 4144⟩, ⟨8, 8, .memory 4104⟩]

def exercise : Option (Nat × Nat × VaList × VaList) := do
  let s ← prologue
  let h ← handle
  let copy ← vaCopy h
  let (v, next) ← vaArg h (readState s) tags
  guard (vaArg (vaEnd copy) (readState s) tags).isNone
  let s ← vaStore s 4288 (← next.live)
  let loaded ← vaLoad s 4288
  return (v.1.toNat, v.2.1.toNat, loaded, ← copy.live)

#guard exercise == some (0x4000000000000000, 37, ⟨16, 64, 2048, 4096⟩, ⟨8, 48, 2048, 4096⟩)
#guard (handle.bind fun h => vaArg h (fun _ => none) tags).isNone
#guard (vaStore state 4288 ⟨48, 304, 0, 0⟩).isNone
#guard ((Cursor.mk 6 8 0).saveRanges 8 0) == some []
#guard ((Cursor.mk 5 2 0).saveRanges 3 4096) ==
  some [(⟨0, 8, .register (.gp .r9)⟩, ⟨0, 8, .memory 4136⟩),
    (⟨0, 16, .register (.vector 2 0)⟩, ⟨0, 16, .memory 4176⟩)]
#guard ((Cursor.mk 0 2 0).saveRanges 1 4096).isNone
#guard layout vaListType == some ⟨24, 8, [.memory]⟩
#guard (Range.saved ⟨0, 8, .register (.vector 7 8)⟩ 4096) == some ⟨0, 8, .memory 4264⟩
#guard (Range.saved ⟨0, 8, .register (.vector 7 16)⟩ 4096).isNone
#guard (Range.saved ⟨0, 8, .register (.gp .rax)⟩ 4096).isNone
#guard (Range.saved ⟨0, 8, .memory (2^64-1)⟩ 4096).isNone

-- Fixed values and aggregate returns use the same partial reader. The
-- register holds nonzero excess bits, and the indirect path checks the echo.
def withReg (s : Ffi.State) (r : Reg) (v : Word) : Ffi.State :=
  { s with machine := { s.machine with core := s.machine.core.write r v } }

def directState : Ffi.State :=
  let s := withReg (withReg state .rsi 0xdeadbeef00000025) .rax 0xabcdef1200000025
  { s with vectors := fun _ => 0xff4000000000000000 }

def call : Ffi.Call := ⟨0, 0, directState, none⟩

#guard (readArguments fixed call ((), tags, ()) ()).map
  (fun a => (a.named.1.toNat, a.named.2.1.2.1.toNat)) == some (0xdead, 37)
#guard (readReturn fixed call directState tags).map
  (fun r => (r.value.1.toNat, r.value.2.1.toNat)) == some (0x4000000000000000, 37)

def indirect (echo : Word) (readable : Bool := true) : Option Nat := do
  let bytes := Silmaril.Machine.LittleEndian.encodeWords [12, 34, 56]
  let mem : Silmaril.Process.Memory := ⟨[⟨4096, 24, ⟨readable, true, false⟩⟩], ∅⟩
  let initial := withReg { state with machine := { state.machine with memory := mem } } .rdi 4096
  let m ← mem.writeBytes 4096 bytes
  let s := withReg { initial with machine := { initial.machine with memory := m } } .rax echo
  guard ((readState s ⟨0, 24, .memory 4096⟩).isSome == readable)
  let v ← readReturn hidden { call with initial, resultStorage := some 4096 } s ((), (), (), ())
  return v.value.2.2.1.toNat

#guard indirect 4096 == some 56
#guard indirect 4096 false == some 56
#guard (observeOutput state ⟨0, 8, .memory 4096⟩).isNone
#guard (observeOutput state ⟨0, 1, .memory 0xdead⟩).isNone
#guard (indirect 4097).isNone

def allExtras : Option (Nat × VaList) := do
  let s ← prologue
  let h ← handle
  let (vs, finish) ← vaReadAll (readState s) [mixed] (tags, ()) h
  return (vs.1.2.1.toNat, finish)

#guard allExtras == some (37, ⟨16, 64, 2048, 4096⟩)

-- Entirely symbolic even in the stack base, including any required padding.
example (base save : Nat) (os : List Object) :
    vaWalk ((Cursor.mk 6 7 base).va save) os =
      (((Cursor.mk 6 7 base).allocate false os).1,
        ((Cursor.mk 6 7 base).allocate false os).2.va save) :=
  vaWalk_eq _ _ _

example : (Cursor.mk 6 0 8).step false ⟨16, 8, [.sse, .integer]⟩ =
    (⟨⟨16, 8, [.sse, .integer]⟩, .stack 8⟩, ⟨6, 0, 24⟩) := by decide

example : (Pattern.bits 8 1).Matches (.bits 64 0xdead01) := by decide

end Silmaril.X86.ABI.SysV.Examples
