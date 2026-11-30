module

import Silmaril.Elf.Corpus.SqliteLeaves.Thms

namespace SqliteLeafChecks

open Silmaril.Elf.Corpus.SqliteLeaves
open Silmaril.X86 (MState Word)
open Silmaril.X86.Ext (Loaded Returns undefinedFlags)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory ByteMemory)

private def standalone : FunctionObject :=
  ⟨Entry.memRoundup.name, ⟨0x7000, 0x90 :: Entry.memRoundup.code⟩, 1, .sysv64, []⟩

private def request := Entry.memRoundup.request

example : search standalone = some request := by decide +kernel
example : check standalone request = some .memRoundup := by decide +kernel
example : standalone.entry 0x1000 = 0x8001 := by decide +kernel

example {m : MState} {exit : Word}
    (loaded : Loaded m.memory 0x8001 standalone.body)
    (rip : m.core.rip = 0x8001) (call : CallReady m exit) :
    Returns exit m (Entry.memRoundup.final m exit) :=
  function_returns (f := standalone) (request := request) (bias := 0x1000)
    (by decide +kernel) loaded rip call

example : check { standalone with name := "sqlite3AbsInt32" } request = none :=
  by decide +kernel

example : check standalone { request with ruleId := "Silmaril.X86.Ext.exec" } = none :=
  by decide +kernel

example : check standalone { request with contractId := "constant-preserve-flags" } = none :=
  by decide +kernel

private def mutated : FunctionObject := { standalone with region := ⟨0x7000,
  [0x90, 0x8d, 0x47, 0x06, 0x83, 0xe0, 0xf8, 0xc3]⟩ }

example : check mutated request = none := by decide +kernel

example : check { standalone with entryOffset := 0 } request = none := by decide +kernel
example : check { standalone with relocationOffsets := [3] } request = none := by decide +kernel
example : check { standalone with abi := .ms64 } request = none := by decide +kernel

private def callState (backed : Bool) : MState :=
  ⟨⟨(fun r => if r = .rsp then 0x1008 else 0), 0, undefinedFlags, 0⟩,
    ⟨[⟨0x1008, 8, ⟨true, false, false⟩⟩],
      if backed then Memory.install ∅ 0x1008 (encodeWords [0x2000]) else ∅⟩⟩

private theorem correctSlot :
    (callState true).memory.readBytes 0x1008 8 = some (encodeWords [0x2000]) := by
  have permitted : (callState true).memory.Permitted .read 0x1008 8 := by decide +kernel
  refine Memory.readWith_eq (callState true).memory .read 0x1008 (encodeWords [0x2000])
    permitted ?_
  intro i bound
  exact Memory.install_get _ _ _ i bound

example : CallReady (callState true) 0x2000 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, correctSlot⟩

example : ¬ CallReady (callState false) 0x2000 := by
  intro call
  obtain ⟨_, _, backing⟩ := Silmaril.X86.Memory.readWith_eq_some_iff.mp call.returnSlot
  have first := backing 0 (by decide +kernel)
  change (∅ : ByteMemory).get? 0x1008 = some _ at first
  simp at first

example : ¬ CallReady (callState true) 0x2001 := by
  intro call
  have wrong := call.returnSlot
  change (callState true).memory.readBytes 0x1008 8 = _ at wrong
  rw [correctSlot] at wrong
  exact (by decide +kernel :
    some (encodeWords [0x2000]) ≠ some (encodeWords [0x2001])) wrong

example : liftRoundup standalone = some ⟨7, 0xfffffff8⟩ :=
  roundup_lift (by decide +kernel)

example : liftRoundup mutated = some ⟨6, 0xfffffff8⟩ := by decide +kernel

end SqliteLeafChecks

/-- info: 'Silmaril.Elf.Corpus.SqliteLeaves.function_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Silmaril.Elf.Corpus.SqliteLeaves.function_returns
