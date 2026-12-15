module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Defs

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Correct

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat
open Vex
open AutoVP.PCode (Frame Action Node Op)
open Codec (Layout State)

theorem label (l : Layout) (i : Op) (f : Frame) :
    run l (lower i) f 0 0 0 = AutoVP.PCode.step l i f :=
  Proofs.label l i f

theorem labels (l : Layout) (xs : List Op) (f : Frame) :
    walk l (xs.map lower) f = AutoVP.PCode.walk l xs f :=
  Proofs.labels l xs f

theorem program (bs : List (Nat × List Op)) (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    AutoFlat.execute (bs.map block) l n pc g s = AutoVP.PCode.execute bs l n pc g s :=
  Proofs.program bs l n pc g s
