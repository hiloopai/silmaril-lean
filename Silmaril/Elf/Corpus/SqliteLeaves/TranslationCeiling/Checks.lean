module

import Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling.Thms
import Silmaril.Elf.Corpus.SqliteLeaves.Corpus.Thms
import Silmaril.Semantics.TranslationCeiling.Thms

namespace Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling

open Silmaril.Elf.Staged.Corpus.Sqlite.X8664.Libsqlite3So (F)
open Silmaril.Machine.LittleEndian (encodeWords)
open Silmaril.Process (Memory)
open Silmaril.Semantics.TranslationCeiling (CompleteOn Nontrivial SoundOn)

private def source : RoundupSource := ⟨⟨7, 0xfffffff8⟩, Entry.memRoundup.request⟩

private def corpusFunction : FunctionObject :=
  elfFunction .corpusGccO2 .memRoundup Entry.memRoundup.code

private def call : Call :=
  { exit := 0x2000
    state := ⟨⟨(fun r => if r = .rsp then 0x1008 else if r = .rdi then 9 else 0),
        corpusFunction.entry 0, Silmaril.X86.Ext.undefinedFlags, 0⟩,
      ⟨[⟨0x1008, 8, ⟨true, false, false⟩⟩,
          ⟨(corpusFunction.entry 0).toNat, corpusFunction.body.length, ⟨true, false, true⟩⟩],
        Memory.install (Memory.install ∅ 0x1008 (encodeWords [0x2000]))
          (corpusFunction.entry 0).toNat corpusFunction.body⟩⟩ }

private theorem ready : Ready 0 corpusFunction call := by
  refine ⟨?_, rfl, ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩⟩
  · refine Memory.readWith_eq _ .execute _ corpusFunction.body (by decide +kernel) ?_
    intro i bound
    exact Memory.install_get _ _ _ i bound
  · refine Memory.readWith_eq _ .read 0x1008 (encodeWords [0x2000]) (by decide +kernel) ?_
    intro i bound
    change (Memory.install _ (corpusFunction.entry 0).toNat corpusFunction.body).get? (0x1008 + i) = _
    have beforeCode : 0x1008 + i < (corpusFunction.entry 0).toNat := by
      change i < 8 at bound
      change 0x1008 + i < 0xff10
      omega
    rw [Memory.install_outside _ _ _ _ (.inl beforeCode)]
    exact Memory.install_get _ _ _ i bound

/-- Check the corpus symbol and span, reflect both syntactic checks, and obtain a
real machine return on a backed stack and executable code mapping. -/
theorem corpusRoundupReplay :
    FileEntry F .corpusGccO2 .memRoundup 0 (Entry.memRoundup.address .corpusGccO2) ∧
      (source, corpusFunction) ∈ callProfile 0 ⊓ (bodyMatch ⊓ contractMatch) ∧
      (16 : BitVec 32) ∈ machineReturns corpusFunction call := by
  have joined : (source, corpusFunction) ∈ callProfile 0 ⊓ (bodyMatch ⊓ contractMatch) :=
    ⟨⟨call, ready⟩, by decide +kernel, by decide +kernel⟩
  have value : (16 : BitVec 32) ∈ sourceReturns source call := rfl
  exact ⟨corpus_fileEntry .memRoundup, joined, joint_soundOn 0 joined call ready value⟩

/-- The same accepted pair satisfies the pure bitvector interpretation. -/
theorem corpusRoundupDenotation : (source, corpusFunction) ∈ denotationCeiling :=
  joint_denotation_soundOn 0 corpusRoundupReplay.2.1

/-- The class consisting of the implemented joint checker is nontrivial on
the zero-bias call profile, witnessed by the corpus replay. -/
theorem joint_nontrivial :
    Nontrivial (callProfile 0) (returnCeiling 0) (fun R => R = bodyMatch ⊓ contractMatch) := by
  refine ⟨_, rfl, joint_soundOn 0, ?_⟩
  intro empty
  have accepted := corpusRoundupReplay.2.1
  rw [empty] at accepted
  exact accepted

private def six : RoundupSource := { source with expr := ⟨6, 0xfffffff8⟩ }

-- The checker proposes the approved contract even when the offered IR differs.
example : (six, corpusFunction) ∈ contractMatch ∧ (six, corpusFunction) ∉ bodyMatch := by decide +kernel

/-- Accepting every pair admits a stale IR that returns 8 on the very call
where the pinned machine code returns 16. -/
theorem top_not_soundOn : ¬ SoundOn (callProfile 0) (returnCeiling 0) ⊤ := by
  intro sound
  have pair : (six, corpusFunction) ∈ callProfile 0 ⊓ (⊤ : SetRel RoundupSource FunctionObject) :=
    ⟨⟨call, ready⟩, Set.mem_univ _⟩
  have value : (8 : BitVec 32) ∈ sourceReturns six call := rfl
  have bad : (8 : BitVec 32) ∈ machineReturns corpusFunction call := sound pair call ready value
  obtain ⟨_, ⟨_, _, ran, returned⟩, goodValue⟩ := corpusRoundupReplay.2.2
  obtain ⟨_, badReturns, badValue⟩ := bad
  have eq := Silmaril.X86.Ext.Returns.eq_of_run ran returned badReturns
  rw [eq, goodValue] at badValue
  exact (by decide +kernel : (16 : BitVec 32) ≠ 8) badValue

private def changed : FunctionObject :=
  { corpusFunction with region := ⟨0xff10, [0x8d, 0x47, 0x06, 0x83, 0xe0, 0xf8, 0xc3]⟩ }

-- Decoding still succeeds with the matching IR, but the contract check rejects the altered template.
theorem changed_denotation :
    (six, changed) ∈ denotationCeiling ∧ (six, changed) ∉ contractMatch :=
  ⟨bodyMatch_le_denotationCeiling (by decide +kernel), by decide +kernel⟩

private def wrongContract : RoundupSource :=
  { source with request := { source.request with contractId := "constant-preserve-flags" } }

-- A wrong contract ID rejects a pair with the same expression and return behavior.
theorem joint_not_completeOn :
    ¬ CompleteOn (callProfile 0) (returnCeiling 0) (bodyMatch ⊓ contractMatch) := by
  intro complete
  have valid : (source, corpusFunction) ∈ returnCeiling 0 :=
    joint_soundOn 0 corpusRoundupReplay.2.1
  have inProfile : (wrongContract, corpusFunction) ∈ callProfile 0 ⊓ returnCeiling 0 :=
    ⟨⟨call, ready⟩, valid⟩
  exact (by decide +kernel : (wrongContract, corpusFunction) ∉ contractMatch) (complete inProfile).2

end Silmaril.Elf.Corpus.SqliteLeaves.TranslationCeiling
