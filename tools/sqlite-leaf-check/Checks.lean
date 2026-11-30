module

import Silmaril.Elf.Corpus.SqliteLeaves.Corpus.Thms

namespace SqliteLeafChecks

open Silmaril.Elf.Corpus.SqliteLeaves
open Silmaril.X86 (MState)
open Silmaril.X86.Ext (undefinedFlags)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory ByteMemory)

private def row := approved .corpusGccO2 .memRoundup
private def code := Entry.memRoundup.code

example : accepts .corpusGccO2 .memRoundup row code = true := by decide +kernel

example : accepts .corpusGccO2 .memRoundup { row with entryId := "sqlite3AbsInt32" } code = false :=
  by decide +kernel

example : accepts .corpusGccO2 .memRoundup
    { row with artifactDigest := Profile.matrixClangO2.sha256 } code = false := by decide +kernel

example : accepts .corpusGccO2 .memRoundup
    { row with ruleId := "Silmaril.X86.Ext.exec" } code = false := by decide +kernel

example : accepts .corpusGccO2 .memRoundup
    { row with contractId := "constant-preserve-flags" } code = false := by decide +kernel

example : accepts .corpusGccO2 .memRoundup row
    [0x8d, 0x47, 0x06, 0x83, 0xe0, 0xf8, 0xc3] = false := by decide +kernel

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

example : liftRoundup [0x8d, 0x47, 0x06, 0x83, 0xe0, 0xf8, 0xc3] =
    some ⟨6, 0xfffffff8⟩ := by decide +kernel

end SqliteLeafChecks

/-- info: 'Silmaril.Elf.Corpus.SqliteLeaves.corpus_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Silmaril.Elf.Corpus.SqliteLeaves.corpus_returns
