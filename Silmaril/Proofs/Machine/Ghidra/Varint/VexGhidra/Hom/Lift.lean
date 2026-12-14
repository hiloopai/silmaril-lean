module
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Defs
public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
open Vex

private theorem lookup (h : Program f bs is) (pc : Nat) :
    match bs.find? (·.address == pc), is.find? (·.pc == pc) with
    | none, none => True
    | some b, some i => Step f b i
    | _, _ => False := by
  induction h with
  | nil => trivial
  | @cons b i bs is hs _ ih =>
    simp only [List.find?, hs.1]
    cases i.pc == pc <;> assumption

theorem run (h : Program f bs is) (l : Codec.Layout) (n pc : Nat) (g : Guest) (s : Codec.State) :
    observe f (execute .withMemory bs l n pc g s) = Codec.execute is l n pc (f g) s := by
  induction n generalizing pc g s with
  | zero => rfl
  | succ n ih =>
    have a := lookup h pc
    rw [execute, Codec.execute]
    cases hb : bs.find? (·.address == pc) <;> cases hi : is.find? (·.pc == pc) <;>
      simp only [hb, hi] at a
    all_goals first | contradiction | rfl | skip
    · rename_i b i
      dsimp only
      rw [← a.2]
      cases execBlock .withMemory l b g s with
      | error => rfl
      | ok x => cases x with
        | next p g' s' => exact ih p g' s'
        | done => rfl
end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Proofs
