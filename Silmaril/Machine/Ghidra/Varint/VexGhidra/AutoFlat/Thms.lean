module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoFlat.Defs

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.AutoVP.Thms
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

theorem roundTrip_of (h : AutoVP.PCode.Task.allocation) (m : Mode) (bs : List Raw.Block)
    (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    AutoFlat.execute (roundTrip m bs) l n pc g s = Vex.execute m bs l n pc g s := by
  rw [roundTrip, program, AutoVP.pcode_correct_of h]

/-- Semantic round trip for every base VEX program, including faults at any fuel. -/
theorem roundTrip_correct (m : Mode) (bs : List Raw.Block)
    (l : Layout) (n pc : Nat) (g : Guest) (s : State) :
    AutoFlat.execute (roundTrip m bs) l n pc g s = Vex.execute m bs l n pc g s :=
  roundTrip_of AutoVP.allocation_correct m bs l n pc g s
