module

public import Silmaril.Dwarf.Macros.Encoding
import Silmaril.Dwarf.Wire.Thms

public section
namespace Silmaril.Proofs.Dwarf.Macros
open Silmaril.Dwarf Silmaril.Dwarf.Macros Wire

theorem mapError_ok {ε δ α : Type} (m : Except ε α) (f : ε → δ) (x : α) :
    m.mapError f = .ok x ↔ m = .ok x := by
  cases m <;> simp [Except.mapError]

theorem bind_ok {ε α β : Type} (m : Except ε α) (k : α → Except ε β) (x : β) :
    (m >>= k) = .ok x ↔ ∃ v, m = .ok v ∧ k v = .ok x := by
  cases m <;> simp [bind, Except.bind]

variable {α : Type} {item : Parser (Option α)} {rel : Cursor → Option α → Cursor → Prop}

theorem collect_sound (exactItem : ∀ c x r, item c = .ok (x, r) ↔ rel c x r)
    {k : Nat} {acc xs : List α} {c rest : Cursor} (ok : collect item k acc c = .ok (xs, rest)) :
    ∃ tail, Series rel c tail rest ∧ acc.reverse ++ tail = xs := by
  induction k generalizing acc c with
  | zero => contradiction
  | succ k ih =>
    simp only [collect] at ok
    split at ok
    · contradiction
    · rename_i mid head
      cases Except.ok.inj ok
      exact ⟨[], .done ((exactItem ..).mp head), by simp⟩
    · rename_i v mid head
      split at ok
      · obtain ⟨tail, series, eq⟩ := ih ok
        exact ⟨_, .more ((exactItem ..).mp head) (by assumption) series,
          by simpa [List.append_assoc] using eq⟩
      · contradiction

theorem collect_complete (exactItem : ∀ c x r, item c = .ok (x, r) ↔ rel c x r)
    {xs : List α} {c rest : Cursor} (spec : Series rel c xs rest)
    (k : Nat) (enough : c.remaining < k) (acc : List α) :
    collect item k acc c = .ok (acc.reverse ++ xs, rest) := by
  induction spec generalizing k acc with
  | done term =>
    cases k with
    | zero => omega
    | succ _ => simp [collect, (exactItem ..).mpr term]
  | @more c mid rest x xs head progress tail ih =>
    cases k with
    | zero => omega
    | succ n =>
      simp only [collect, (exactItem ..).mpr head, progress, ↓reduceIte]
      simpa [List.append_assoc] using ih n (by omega) (x :: acc)

theorem read_iff (g : Rule α) (c : Cursor) (x : α) (r : Cursor) :
    g.read c = .ok (x, r) ↔ g.Matches c x r := by
  induction g generalizing c r with
  | value | reject | cursor => simp [Rule.read, Rule.Matches]
  | number => simp only [Rule.read, Rule.Matches, field, mapError_ok, uint_iff]
  | slice => simp only [Rule.read, Rule.Matches, field, mapError_ok, take_iff]
  | unsigned => simp only [Rule.read, Rule.Matches, field, mapError_ok, uleb_iff]
  | signed => simp only [Rule.read, Rule.Matches, field, mapError_ok, sleb_iff]
  | string => simp only [Rule.read, Rule.Matches, field, mapError_ok, zbytes_iff]
  | sequence first next ih ik =>
    simp only [Rule.read, bind_ok, Rule.Matches]
    constructor
    · rintro ⟨⟨v, mid⟩, h, tail⟩
      exact ⟨v, mid, (ih ..).mp h, (ik v ..).mp tail⟩
    · rintro ⟨v, mid, h, tail⟩
      exact ⟨(v, mid), (ih ..).mpr h, (ik v ..).mpr tail⟩
  | series g ih =>
    constructor
    · intro h
      obtain ⟨xs, hs, rfl⟩ := collect_sound ih h
      exact hs
    · intro h
      exact collect_complete ih h _ (Nat.lt_succ_self _) []

theorem scanSection_iff (e : Endian) (p : Profile) (bs : ByteArray) (us : List Records) :
    scanSection e p bs = .ok us ↔ Encodes e p bs us := by
  simp only [scanSection, bind_ok, Encodes]
  constructor
  · rintro ⟨⟨xs, r⟩, read, ok⟩
    dsimp at ok
    split at ok
    · cases Except.ok.inj ok
      exact ⟨r, (read_iff ..).mp read, by assumption⟩
    · contradiction
  · rintro ⟨r, spec, endPos⟩
    exact ⟨(us, r), (read_iff ..).mpr spec, by simp [endPos]⟩

end Silmaril.Proofs.Dwarf.Macros
