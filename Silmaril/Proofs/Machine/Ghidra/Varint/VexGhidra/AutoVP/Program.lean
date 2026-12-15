module

public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoVP.Correct
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Step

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

theorem backend (h : PCode.Task.allocation) (m : Mode) (bs : List Raw.Block) (l : Layout)
    (n pc : Nat) (g : Guest) (s : State) :
    PCode.execute (PCode.program m bs) l n pc g s = Vex.execute m bs l n pc g s := by
  unfold PCode.program
  unfold PCode.Task.allocation at h
  induction n generalizing pc g s with
  | zero => rfl
  | succ n ih =>
    simp only [PCode.execute, Vex.execute, List.find?_map, Function.comp_def]
    cases bs.find? (·.address == pc) <;> simp only [Option.map, h, block, ih]
    rfl
