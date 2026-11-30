module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.Defs

/-! Call observations for the SQLite one-byte varint slice in the Open9 model. -/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteOneByteVarint

open Silmaril.X86

/-- A call site and its observed target, both in ELF virtual address coordinates. -/
structure CallEvent where
  site : Nat
  target : Nat
  deriving DecidableEq, Repr

/-- The single edge of the slice, in the pinned ELF's virtual address space. -/
def expectedCall : CallEvent := ⟨0x117ba, 0x10a40⟩

/-- Project a successfully executed instruction to its call observations. The target
comes from the successor RIP, including for an indirect call. -/
def stepCalls (bias : Word) (i : Ext9.Instr) (before after : State) : List CallEvent :=
  match i with
  | .ext8 (.base (.call _)) | .new (.callInd _) =>
      [⟨(before.rip - bias).toNat, (after.rip - bias).toNat⟩]
  | _ => []

/-- Call observations of a finite Open9 execution prefix. Each step observes the
actual fetched instruction and its successful successor. The last state may be
the first returned state, and stepping from a returned state is excluded. -/
inductive CallTrace (bias : Word) (entry : MState) :
    MState → List CallEvent → MState → Prop where
  | nil (s : MState) : CallTrace bias entry s [] s
  | cons {s next t : MState} {i : Ext9.Instr} {len : Nat} {calls : List CallEvent}
      (beforeReturn : ¬ FnContract.Returned Open9.isa entry s)
      (fetch : MemEvent.open9Fetch s.memory s.core.rip.toNat = some (i, len))
      (step : Open9.step s = some next)
      (rest : CallTrace bias entry next calls t) :
      CallTrace bias entry s (stepCalls bias i s.core next.core ++ calls) t

end Silmaril.Elf.Corpus.SqliteOneByteVarint
