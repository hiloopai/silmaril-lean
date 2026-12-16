module

public import Silmaril.Dwarf.Location.Control.Code.Defs

public section

namespace Silmaril.Proofs.Dwarf.Location.Control

open Silmaril.Dwarf Silmaril.Dwarf.Location Silmaril.Dwarf.Location.Control

private theorem scan_spec (ctx : Context) (block : Wire.Cursor) (fuel : Nat) (c : Wire.Cursor)
    (acc code : List Instruction) (h : readProgram.scan ctx block fuel c acc = .ok code) :
    ∃ tail, Disassembles ctx block.pos c tail ∧ code = acc.reverse ++ tail := by
  induction fuel generalizing c acc with
  | zero =>
    rw [readProgram.scan] at h
    split at h
    · exact ⟨[], .done c (by grind), by simpa using (Except.ok.inj h).symm⟩
    · cases h
  | succ fuel ih =>
    rw [readProgram.scan] at h
    split at h
    · exact ⟨[], .done c (by grind), by simpa using (Except.ok.inj h).symm⟩
    · cases hr : readAction ctx c with
      | error e => simp [hr, Except.mapError, bind, Except.bind] at h
      | ok pair =>
        obtain ⟨op, rest⟩ := pair
        simp only [hr, Except.mapError, bind, Except.bind] at h
        obtain ⟨tail, hd, eq⟩ := ih _ _ h
        exact ⟨_, .more hr hd, by simpa [List.append_assoc] using eq⟩

theorem readProgram_spec (ctx : Context) (block : Wire.Cursor) (p : Checked)
    (h : readProgram ctx block = .ok p) :
    p.val.size = ctx.size ∧ p.val.stop = block.remaining ∧
      Disassembles ctx block.pos block p.val.code := by
  unfold readProgram at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  · cases hr : readProgram.scan ctx block block.remaining block [] with
    | error e => simp [hr, bind, Except.bind] at h
    | ok code =>
      simp only [hr, bind, Except.bind, Program.validate] at h
      split at h
      · cases Except.ok.inj h
        obtain ⟨is, hd, eq⟩ := scan_spec ctx block block.remaining block [] code hr
        exact ⟨rfl, rfl, eq ▸ hd⟩
      · cases h

end Silmaril.Proofs.Dwarf.Location.Control
