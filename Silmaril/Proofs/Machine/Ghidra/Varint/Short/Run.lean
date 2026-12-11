module

public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Short.Defs

namespace Silmaril.Machine.Ghidra.Varint.Short.Proofs

open Codec

/-- Name the registers after a straight-line, register-only packet. The
execution lemmas check success separately on the actual caller and layout. -/
@[expose] public def after (ops : List Op) (r : Regs) : Regs :=
  match executeOps {} 0 ops ⟨r, []⟩ {} with
  | .ok (.next _ q _) => q
  | _ => r

public theorem load_ok {l : Layout} {s t : State} {p a : Nat}
    (h : load l s p = .ok (a, t)) :
    a < 256 ∧ byteAt? s p = some a.toUInt8 ∧ byteAt? t = byteAt? s := by
  have lower : s.base ≤ p := by
    by_cases bad : s.base ≤ p
    · exact bad
    simp [load, region, bad, bind, Except.bind] at h
  cases ht : region l s .load p 1 with
  | error e => simp [load, ht, bind, Except.bind] at h
  | ok tag =>
    cases hb : s.bytes[p - s.base]?.join with
    | none => simp [load, ht, hb, bind, Except.bind] at h
    | some v =>
      simp [load, ht, hb, bind, Except.bind] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨v.toNat_lt, by simp [byteAt?, lower, hb], rfl⟩

public theorem second_small {l : Layout} {s t u : State} {a b : Nat}
    (hs : shortInput s l) (ha : load l s l.buffer = .ok (a, t)) (large : ¬ a < 128)
    (hb : load l t (l.buffer + 1) = .ok (b, u)) : b < 128 := by
  obtain ⟨ha', first, same⟩ := load_ok ha
  obtain ⟨hb', second, _⟩ := load_ok hb
  rw [same] at second
  have short := hs _ _ first second
  simp [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb', large] at short
  exact short

end Silmaril.Machine.Ghidra.Varint.Short.Proofs
