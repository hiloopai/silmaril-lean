module

public import Silmaril.Elf.Corpus.SqliteJulianDay.Bag.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag

public section

namespace Silmaril.Elf.Corpus.SqliteJulianDay.Bag

open Silmaril.Semantics.FunctionBag
open Silmaril.X86 (MState Word)

theorem leaf_shape_valid (slot : Nat) : (leafShape slot).Valid := by
  simp [leafShape, Shape.Valid, leafExport]

/-- Every admitted source step is simulated by the register IR with the
same full modeled state and ordered data accesses. -/
theorem validation (base slot : Nat) (exit : Word) :
    Validation (sameInterface slot) ((assembly slot).step (MachineStep base slot exit))
      ((registerIR slot).step (IRStep exit)) (Admitted base slot exit) Eq :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag.validation base slot exit

theorem oneMember {raw : Silmaril.Formats.ELF.Bytes} {base slot : Nat} {exit : Word} {m : MState}
    (bound : LeafBound raw) (entry : Admitted base slot exit leaf m) :
    ∃ final,
      Run ((assembly slot).step (MachineStep base slot exit)) leaf m [⟨.load, slot, 8, false⟩] none final ∧
      Run (Step.Within (leafShape slot) ((registerIR slot).step (IRStep exit)))
        leaf m [⟨.load, slot, 8, false⟩] none final ∧
      final.core.read .rax = result (m.core.read .rdi) ∧ final.memory = m.memory :=
  Silmaril.Proofs.Elf.Corpus.SqliteJulianDay.Bag.oneMember bound entry

end Silmaril.Elf.Corpus.SqliteJulianDay.Bag
