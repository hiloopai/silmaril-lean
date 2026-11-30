module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall

public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call

open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState)
open Silmaril.X86.MemEvent (Event)
open Silmaril.Process (Memory)

theorem siblings_valid (slot : Nat) (tailEffects : List Event) : (siblings slot tailEffects).Valid :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall.siblings_valid slot tailEffects

theorem flattened (slot : Nat) (tailEffects : List Event) :
    let w := link slot tailEffects
    w.flatten.imports = [errorTail tailEffects] ∧
    w.flatten.exports = [leafExport slot] ∧
    w.flatten.wires = [⟨caller, callSite, leaf⟩] ∧
    w.flatten.effects = (siblings slot tailEffects).effects :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall.flattened slot tailEffects

theorem placed_from_object {raw : Silmaril.Formats.ELF.Bytes} (bound : Bound raw) :
    placedFromObject raw = some callBytes.toArray :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall.placed_from_object bound

/-- From the relocated CALL in computeYMD to its continuation, native execution
and the register IR agree on state and the ordered store/load trace. -/
theorem linkedCut {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (bound : Bound raw) (ready : Ready raw pre) (tailEffects : List Event) :
    let slot := stackSlot pre
    let w := link slot tailEffects
    let trace := [store slot, load slot]
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (assemblyStep raw slot))) caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (irStep raw slot))) caller pre trace none final ∧
      final.core.rip = continuation ∧ final.core.read .rsp = pre.core.read .rsp ∧
      final.core.read .rax = result (pre.core.read .rdi) ∧
      Memory.WritesOnly pre.memory final.memory slot 8 :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.BagCall.linkedCut bound ready tailEffects

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Call
