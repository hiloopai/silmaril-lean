module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Correct

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP
open Vex
open Codec (Layout State)
namespace Proofs

theorem program (m : Mode) (bs : List Raw.Block) (l : Layout)
    (n pc : Nat) (g : Guest) (s : State) :
    execute m (bs.map lower) l n pc g s = Vex.execute m bs l n pc g s := by
  induction n generalizing pc g s with
  | zero => rfl
  | succ n ih =>
    simp only [execute, Vex.execute, List.find?_map, Function.comp_def, lower]
    cases bs.find? (·.address == pc) <;> simp only [Option.map, lower, block, ih]
    rfl
