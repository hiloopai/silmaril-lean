module

public import Silmaril.Dwarf.Frame.Decoder.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Dwarf.Frame.Grammar.Thms
import Silmaril.Dwarf.Frame.Expression.Thms
import Silmaril.Proofs.Dwarf.Frame.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Decode

theorem raw_iff (e : Wire.Endian) (w : Width) (factor : Int)
    (c : Wire.Cursor) (op : Instr) (rest : Wire.Cursor) :
    rawInstruction e w factor c = .ok (op, rest) ↔ Grammar.Encodes e w factor c op rest := by
  simp only [rawInstruction, Grammar.field_ok, Wire.uint_iff, Grammar.Encodes]
  constructor
  · rintro ⟨code, mid, field, h⟩
    cases shape : Grammar.opcode w factor code with
    | none => simp [shape] at h
    | some p =>
      simp only [shape, Grammar.Pattern.read_iff] at h
      exact ⟨code, mid, p, field, shape, h⟩
  · rintro ⟨code, mid, p, field, shape, args⟩
    exact ⟨code, mid, field, by simpa [shape, Grammar.Pattern.read_iff] using args⟩

theorem instruction_iff (e : Wire.Endian) (w : Width) (factor : Int)
    (c : Wire.Cursor) (op : Instr) (rest : Wire.Cursor) :
    instruction e w factor c = .ok (op, rest) ↔
      Grammar.Encodes e w factor c op rest ∧ Expression.Allowed e w op := by
  rw [← raw_iff]
  unfold instruction
  cases rawInstruction e w factor c with
  | error err => simp [Except.bind]
  | ok x =>
    obtain ⟨i, r⟩ := x
    simp only [Except.bind, Except.ok.injEq, Prod.mk.injEq]
    cases ho : Expression.operand i with
    | none => simp [Expression.Allowed]; grind
    | some pair =>
      obtain ⟨d, bs⟩ := pair
      cases hb : Expression.check e w d bs with
      | error err =>
        simp [Expression.Allowed, ← Expression.check_iff, hb]; grind
      | ok _ =>
        simp [Expression.Allowed, ← Expression.check_iff, hb]; grind

private theorem loop_sound (e : Wire.Endian) (w : Width) (f : Int) (k : Nat)
    (c : Wire.Cursor) (acc ops : List Instr)
    (h : stream.loop (instruction e w f) k c acc = .ok ops) :
    ∃ tail, ProgramBytes e w f c tail ∧ ops = acc.reverse ++ tail := by
  induction k generalizing c acc with
  | zero =>
    rw [stream.loop] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using h.symm⟩
    · contradiction
  | succ k ih =>
    rw [stream.loop] at h
    split at h
    · exact ⟨[], .done (by assumption), by simpa using h.symm⟩
    · cases hi : instruction e w f c with
      | error err => simp [hi, bind, Except.bind] at h
      | ok pair =>
        obtain ⟨op, rest⟩ := pair
        simp only [hi, bind, Except.bind] at h
        obtain ⟨ops, tail, eq⟩ := ih rest (op :: acc) h
        obtain ⟨enc, allowed⟩ := (instruction_iff ..).mp hi
        exact ⟨op :: ops, .next enc allowed tail, by simpa using eq⟩

private theorem loop_complete {e : Wire.Endian} {w : Width} {f : Int} {c : Wire.Cursor}
    {ops : List Instr} (h : ProgramBytes e w f c ops) (k : Nat) (acc : List Instr)
    (enough : c.remaining ≤ k) :
    stream.loop (instruction e w f) k c acc = .ok (acc.reverse ++ ops) := by
  induction h generalizing k acc with
  | done hp => rw [stream.loop.eq_def, ite_eq_left hp, List.append_nil]
  | @next c rest op ops head allowed _ ih =>
    obtain ⟨n, adv⟩ := head.advanced
    have := rest.bounded.1
    unfold Wire.Advanced Wire.Cursor.remaining at *
    have nonempty : c.pos ≠ c.limit := by omega
    cases k with
    | zero => omega
    | succ k =>
      have hi := (instruction_iff ..).mpr ⟨head, allowed⟩
      rw [stream.loop, ite_eq_right nonempty]
      simp only [hi, bind, Except.bind]
      simpa using ih k (op :: acc) (by omega)

theorem program_iff (e : Wire.Endian) (w : Width) (factor : Int) (c : Wire.Cursor)
    (ops : List Instr) : stream (instruction e w factor) c = .ok ops ↔
      ProgramBytes e w factor c ops := by
  constructor
  · intro h
    obtain ⟨_, hs, eq⟩ := loop_sound e w factor c.remaining c [] ops h
    rw [eq]
    exact hs
  · intro h
    exact loop_complete h c.remaining [] (Nat.le_refl _)

end Silmaril.Proofs.Dwarf.Frame
