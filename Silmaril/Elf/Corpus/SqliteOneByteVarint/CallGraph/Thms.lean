module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.CallGraph
import Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.Run

public section

namespace Silmaril.Elf.Corpus.SqliteOneByteVarint

open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So (F)
open Silmaril.X86

/-- Every finite Open9 run through the first outer return admits a call projection,
and forgetting the observations gives an ordinary run with the same return guard. -/
theorem callTrace_iff_runsIn {bias : Word} {entry s t : MState} :
    (∃ calls, CallTrace bias entry s calls t) ↔
      FnContract.RunsIn Open9.isa (fun m => ¬ FnContract.Returned Open9.isa entry m) s t :=
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.callTrace_iff_runsIn

/-- The exact call trace at first return given the two executable memory windows. -/
theorem firstReturnWithCalls_of_loaded {bias : Word} {entry : MState} {byte : Byte}
    (loaded : ∀ w : Window, Ext.Loaded entry.memory (bias + BitVec.ofNat 64 w.va) w.code)
    (admit : Entry bias entry byte) :
    ∃ final, Result bias entry final byte ∧ CallTrace bias entry entry [expectedCall] final :=
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.firstReturnWithCalls_of_loaded loaded admit

/-- Every admitted loaded-image execution reaches its first return with the single
call at ELF VA `0x117ba` to ELF VA `0x10a40`. -/
theorem firstReturnWithCalls {bias : Word} {entry : MState} {byte : Byte}
    (placement : Placement F bias.toNat)
    (image : Link.ElfBind.RoLoaded F bias entry.memory)
    (admit : Entry bias entry byte) :
    ∃ final, Result bias entry final byte ∧ CallTrace bias entry entry [expectedCall] final :=
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.firstReturnWithCalls placement image admit

/-- Every admitted execution prefix has either zero calls or the single expected call. -/
theorem callTrace_prefix {bias : Word} {entry reached : MState} {byte : Byte}
    {calls : List CallEvent} (placement : Placement F bias.toNat)
    (image : Link.ElfBind.RoLoaded F bias entry.memory)
    (admit : Entry bias entry byte) (trace : CallTrace bias entry entry calls reached) :
    calls <+: [expectedCall] :=
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.callTrace_prefix placement image admit trace

/-- The observed site-target relation across all prefixes of each admitted execution
is exactly the singleton edge, ready to compare with a site-specific graph. -/
theorem observedCall_iff {bias : Word} {entry : MState} {byte : Byte}
    (placement : Placement F bias.toNat)
    (image : Link.ElfBind.RoLoaded F bias entry.memory)
    (admit : Entry bias entry byte) (event : CallEvent) :
    (∃ calls reached, CallTrace bias entry entry calls reached ∧ event ∈ calls) ↔
      event = expectedCall :=
  Silmaril.Proofs.Elf.Corpus.SqliteOneByteVarint.observedCall_iff placement image admit event

end Silmaril.Elf.Corpus.SqliteOneByteVarint
