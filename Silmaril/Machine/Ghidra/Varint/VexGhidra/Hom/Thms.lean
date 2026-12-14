module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Laws
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Hom.Lift

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

theorem forward : toCodec bs = some is ↔ Paired bs is := Proofs.forward

theorem backward : toVex is = some bs ↔ Paired bs is := Proofs.backward

/-- Both exact syntax round trips, including ordering and marker metadata. -/
theorem inverse : toCodec bs = some is ↔ toVex is = some bs :=
  forward.trans backward.symm

theorem unit : toCodec [] = some [] ∧ toVex [] = some [] := ⟨rfl,rfl⟩

theorem codec_append (a b : List Raw.Block) :
    toCodec (a ++ b) = (toCodec a).bind fun u => (toCodec b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem vex_append (a b : List Codec.Instr) :
    toVex (a ++ b) = (toVex a).bind fun u => (toVex b).map (u ++ ·) :=
  Proofs.append _ _ _ _ _

theorem Program.append (h : Program f bs is) (k : Program f cs js) :
    Program f (bs ++ cs) (is ++ js) := by
  induction h with
  | nil => exact k
  | cons step _ ih => exact .cons step ih

theorem rejectV : toCodec bs = none ↔ ¬ ∃ is, Paired bs is := by
  simp only [← forward]
  cases toCodec bs <;> simp

theorem rejectC : toVex is = none ↔ ¬ ∃ bs, Paired bs is := by
  simp only [← backward]
  cases toVex is <;> simp

theorem simulation (h : Paired bs is) : Program regs bs is := Proofs.program h

theorem run (h : Program f bs is) (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe f (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (f g) s :=
  Proofs.run h l n pc g s

theorem preserves (h : toCodec bs = some is ∨ toVex is = some bs)
    (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe regs (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (regs g) s :=
  run (simulation (h.elim forward.mp backward.mp)) l n pc g s

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
