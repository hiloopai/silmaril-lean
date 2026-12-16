module

public import Silmaril.Machine.SQLite.SelectDigit.Defs
public import Silmaril.Formats.Grammar.Prefix.Thms

/-! Correctness of the scalar action in Neel Krishnaswami's typed λ_iter
and of the two prefix contracts. See NOTICES/KrishnaswamiSSA. -/

public section

namespace Silmaril.Proofs.Machine.SQLite.SelectDigit

open Silmaril.Machine.SQLite.SelectDigit Silmaril.Formats.Grammar.Prefix
open Silmaril.Formats.Tokenization (Postfix)

theorem decode_eq (b : UInt8) (h : 48 ≤ b.toNat) : decode b = b.toNat - 48 := by
  change (b.toBitVec - 48#8).toNat = _
  exact BitVec.toNat_sub_of_le h

theorem digit_models : Models digit digitSpec := by
  intro input n r
  cases input with
  | nil => simp [digit, digitSpec]
  | cons b xs =>
    by_cases h : 48 ≤ b.toNat ∧ b.toNat ≤ 57
    · simp [digit, digitSpec, h, decode_eq b h.1, and_assoc, eq_comm]
      grind
    · simp [digit, digitSpec, h, and_assoc]
      grind

theorem statement_models {p : Parser Nat} (hp : Models p digitSpec) :
    Models (statement p) statementSpec := by
  apply bind_models (literal_models _)
  intro _
  apply bind_models hp
  intro n
  apply bind_models (literal_models _)
  intro _ input value rest
  simp [eq_comm]

theorem spec_eq (k : Key) : spec k = Spec.ofPrefix (grammar k) := by
  funext input n rest
  apply propext
  cases k with
  | digit =>
    constructor
    · rintro ⟨b, e, lo, hi, v⟩
      exact ⟨[b], ⟨b, lo, hi, v, rfl⟩, e⟩
    · rintro ⟨_, ⟨b, lo, hi, v, rfl⟩, e⟩
      exact ⟨b, e, lo, hi, v⟩
  | statement =>
    constructor
    · rintro ⟨_, _, ⟨_, ⟨_, rfl⟩, rfl⟩, _, _, ⟨b, rfl, lo, hi, v⟩,
        _, _, ⟨_, ⟨_, rfl⟩, rfl⟩, rfl, rfl⟩
      exact ⟨_, ⟨[b], ⟨b, lo, hi, v, rfl⟩, rfl⟩, by simp [List.append_assoc]⟩
    · rintro ⟨_, ⟨_, ⟨b, lo, hi, v, rfl⟩, rfl⟩, rfl⟩
      exact ⟨lead, b :: 59 :: rest, ⟨lead, ⟨rfl, rfl⟩, by simp [List.append_assoc]⟩,
        n, 59 :: rest, ⟨b, rfl, lo, hi, v⟩, [59], rest, ⟨[59], ⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩

end Silmaril.Proofs.Machine.SQLite.SelectDigit
