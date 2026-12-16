module

public import Silmaril.Dwarf.Frame.Expression.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Frame.Grammar

public section
namespace Silmaril.Proofs.Dwarf.Frame

open Silmaril.Dwarf Silmaril.Dwarf.Frame Silmaril.Dwarf.Frame.Expression

private theorem inspect_safe (e : Wire.Endian) (w : Width) (k : Nat) (c : Wire.Cursor)
    (depth : Nat) (h : inspect e w k c depth = .ok ()) : Safe e w c depth := by
  induction k generalizing c depth with
  | zero =>
    unfold inspect at h
    split at h
    · split at h
      · exact .done (by assumption) (by assumption)
      · contradiction
    · contradiction
  | succ k ih =>
    rw [inspect] at h
    split at h
    · split at h
      · exact .done (by assumption) (by assumption)
      · contradiction
    · obtain ⟨code, mid, hb, h⟩ := (Grammar.field_ok ..).mp h
      split at h
      · contradiction
      · rename_i allowed
        cases shape : operator w code with
        | none => simp [shape] at h
        | some p =>
          cases args : p.read Fault.wire e mid with
          | error err => simp [shape, args, Except.bind] at h
          | ok pair =>
            obtain ⟨effect, rest⟩ := pair
            simp only [shape, args, Except.bind] at h
            split at h
            · contradiction
            · rename_i size
              split at h
              · exact .next ((Wire.uint_iff ..).mp hb) allowed shape
                  ((Grammar.pattern_ok ..).mp args) (by simpa using size) (by assumption) (ih _ _ h)
              · contradiction

private theorem inspect_complete {e : Wire.Endian} {w : Width} {c : Wire.Cursor}
    {depth : Nat} (s : Safe e w c depth) (k : Nat) (enough : c.remaining ≤ k) :
    inspect e w k c depth = .ok () := by
  induction s generalizing k with
  | done hp hd => rw [inspect.eq_def, ite_eq_left hp, ite_eq_left hd]
  | @next c mid rest code depth p eff head allowed shape args word stack tail ih =>
    have byte := (Wire.uint_iff ..).mpr head
    have read := (Grammar.pattern_ok Fault.wire ..).mpr args
    obtain ⟨_, part, _⟩ := head
    obtain ⟨_, move⟩ := Grammar.pattern_span args
    have := mid.bounded.1
    have := part.2.2.2
    unfold Wire.Advanced Wire.Cursor.remaining at *
    have nonempty : c.pos ≠ c.limit := by omega
    cases k with
    | zero => omega
    | succ k =>
      rw [inspect, ite_eq_right nonempty]
      simp only [Silmaril.Dwarf.Frame.Grammar.field, byte, ite_eq_right allowed, shape, read,
        Except.bind, word, ne_eq, not_true_eq_false, ↓reduceIte, ite_eq_left stack]
      apply ih
      omega

theorem check_iff (e : Wire.Endian) (w : Width) (depth : Nat) (bs : List UInt8) :
    Expression.check e w depth bs = .ok () ↔ Admitted e w depth bs := by
  unfold Expression.check Admitted
  split
  · simp_all
  · split
    · constructor
      · intro h
        exact ⟨by assumption, by assumption, inspect_safe _ _ _ _ _ h⟩
      · rintro ⟨_, _, h⟩
        exact inspect_complete h _ (by simp [Wire.Cursor.remaining, Wire.Cursor.ofBytes, ByteArray.size])
    · simp_all; omega

end Silmaril.Proofs.Dwarf.Frame
