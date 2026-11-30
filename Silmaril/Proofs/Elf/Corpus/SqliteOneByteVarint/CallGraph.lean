module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.Run
import Silmaril.X86.MemEvent.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint

open Silmaril.Elf.Corpus.SqliteOneByteVarint
open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So (F)
open Silmaril.X86

theorem callTrace_iff_runsIn {bias : Word} {entry s t : MState} :
    (∃ calls, CallTrace bias entry s calls t) ↔
      FnContract.RunsIn Open9.isa (fun m => ¬ FnContract.Returned Open9.isa entry m) s t := by
  constructor
  · rintro ⟨_, trace⟩
    induction trace with
    | nil s => exact .refl s
    | cons before _ step _ ih => exact .step before step ih
  · intro run
    induction run with
    | refl s => exact ⟨[], .nil s⟩
    | step before step _ ih =>
      obtain ⟨i, len, fetch, _⟩ := MemEvent.open9_step_sc step
      obtain ⟨calls, trace⟩ := ih
      exact ⟨_, .cons before fetch step trace⟩

private theorem prefix_of_returned {bias : Word} {entry s reached final : MState}
    {calls complete : List CallEvent}
    (full : CallTrace bias entry s complete final)
    (returned : FnContract.Returned Open9.isa entry final)
    (partialTrace : CallTrace bias entry s calls reached) : calls <+: complete := by
  induction partialTrace generalizing complete final with
  | nil _ => exact List.nil_prefix
  | cons before fetch step _ ih =>
    cases full with
    | nil _ => exact (before returned).elim
    | cons _ fetch' step' rest' =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (fetch.symm.trans fetch'))
      cases Option.some.inj (step.symm.trans step')
      obtain ⟨suffix, tail⟩ := ih rest' returned
      exact ⟨suffix, by rw [List.append_assoc, tail]⟩

theorem callTrace_prefix {bias : Word} {entry reached : MState} {byte : Byte}
    {calls : List CallEvent} (placement : Silmaril.Elf.Placement F bias.toNat)
    (image : Silmaril.Elf.Link.ElfBind.RoLoaded F bias entry.memory)
    (admit : Entry bias entry byte) (trace : CallTrace bias entry entry calls reached) :
    calls <+: [expectedCall] := by
  obtain ⟨_, result, complete⟩ := firstReturnWithCalls placement image admit
  exact prefix_of_returned complete result.firstReturn.2 trace

theorem observedCall_iff {bias : Word} {entry : MState} {byte : Byte}
    (placement : Silmaril.Elf.Placement F bias.toNat)
    (image : Silmaril.Elf.Link.ElfBind.RoLoaded F bias entry.memory)
    (admit : Entry bias entry byte) (event : CallEvent) :
    (∃ calls reached, CallTrace bias entry entry calls reached ∧ event ∈ calls) ↔
      event = expectedCall := by
  constructor
  · rintro ⟨_, _, trace, mem⟩
    have included := callTrace_prefix placement image admit trace
    exact List.mem_singleton.mp (included.sublist.subset mem)
  · rintro rfl
    obtain ⟨final, _, trace⟩ := firstReturnWithCalls placement image admit
    exact ⟨[expectedCall], final, trace, by simp⟩

end Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint
