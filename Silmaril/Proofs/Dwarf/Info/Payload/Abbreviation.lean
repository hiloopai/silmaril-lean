module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor)

variable {c rest : Cursor} {p : Profile} {v : Version}

private theorem declarations_sound {α : Type} {r : List α → Read.Parser (Option α)}
    {P : Cursor → Option α → Cursor → Prop} {xs : List α}
    (step : ∀ out start x stop, r out start = .ok (x, stop) → P start x stop)
    (ok : Read.declarations r c = .ok (xs, rest)) : Declarations P c xs rest := by
  let next : List α → Read.Parser (List α ⊕ List α) := fun out => do
    match ← r out with
    | none => return .inl out.reverse
    | some x => return .inr (x :: out)
  have aux (fuel : Nat) (out : List α) (cur : Cursor)
      (h : Read.scan.go next fuel out cur = .ok (xs, rest)) :
      ∃ ys, xs = out.reverse ++ ys ∧ Declarations P cur ys rest := by
    induction fuel generalizing out cur with
    | zero => contradiction
    | succ n ih =>
      rw [Read.scan.go] at h
      obtain ⟨st, mid, item, tail⟩ := bind_iff.mp h
      obtain ⟨x, stop, hx, eq⟩ := bind_iff.mp item
      have bytes := step _ _ _ _ hx
      cases x with
      | none =>
        cases eq
        cases tail
        exact ⟨[], by simp, .stop bytes⟩
      | some a =>
        cases eq
        obtain ⟨ys, eq, ds⟩ := ih _ _ tail
        exact ⟨a :: ys, by simpa using eq, .cons bytes ds⟩
  obtain ⟨ys, eq, ds⟩ := aux (c.remaining + 1) [] c ok
  simpa [eq] using ds

theorem unsigned_field {n : Nat} (ok : Read.field Wire.uleb c = .ok (n, rest)) :
    Unsigned c n rest :=
  (Wire.uleb_iff ..).mp (field_iff.mp ok)

theorem spec_sound {out : List Spec} {s : Option Spec}
    (ok : Read.spec p v out c = .ok (s, rest)) : SpecBytes c s rest := by
  unfold Read.spec at ok
  obtain ⟨name, mid, hn, tail⟩ := bind_iff.mp ok
  obtain ⟨form, stop, hf, eq⟩ := bind_iff.mp tail
  dsimp only at eq
  split at eq
  · rename_i zeros
    simp only [Bool.and_eq_true, beq_iff_eq] at zeros
    obtain ⟨rfl, rfl⟩ := zeros
    cases eq
    exact ⟨mid, unsigned_field hn, unsigned_field hf⟩
  · cases hh : Read.specError p v out name form <;> simp only [hh] at eq
    · split at eq
      · rename_i implicitForm
        obtain ⟨ic, last, hc, result⟩ := bind_iff.mp eq
        cases result
        obtain ⟨n, h, rfl⟩ := map_iff.mp hc
        exact ⟨mid, stop, unsigned_field hn, unsigned_field hf,
          eq_of_beq implicitForm, (Wire.sleb_iff ..).mp (field_iff.mp h)⟩
      · rename_i other
        cases eq
        exact ⟨mid, _, unsigned_field hn, unsigned_field hf, by simpa using other, rfl⟩
    · contradiction

theorem specs_sound {xs : List Spec} (ok : Read.specs p v c = .ok (xs, rest)) :
    Declarations SpecBytes c xs rest :=
  declarations_sound (fun _ _ _ _ => spec_sound) ok

theorem abbreviation_sound {out : List Abbreviation} {a : Option Abbreviation}
    (ok : Read.abbreviation p v out c = .ok (a, rest)) : AbbreviationBytes c a rest := by
  unfold Read.abbreviation at ok
  obtain ⟨code, i, hc, tail⟩ := bind_iff.mp ok
  dsimp only at tail
  split at tail
  · rename_i zero
    cases tail
    simpa [AbbreviationBytes, eq_of_beq zero] using unsigned_field hc
  · rename_i nonzero
    split at tail
    · contradiction
    · obtain ⟨tag, j, ht, tail⟩ := bind_iff.mp tail
      split at tail
      · contradiction
      · obtain ⟨flag, k, hb, tail⟩ := bind_iff.mp tail
        split at tail
        · contradiction
        · obtain ⟨specs, stop, hs, result⟩ := bind_iff.mp tail
          cases result
          have flagEq : (if flag == 1 then 1 else 0) = flag := by
            simp only [beq_iff_eq]
            split <;> omega
          refine ⟨i, j, k, by simpa using nonzero, unsigned_field hc, unsigned_field ht, ?_,
                  specs_sound hs⟩
          rw [flagEq]
          exact (Wire.uint_iff ..).mp (field_iff.mp hb)

theorem abbreviations_sound {xs : List Abbreviation}
    (ok : Read.abbreviations p v c = .ok (xs, rest)) : Declarations AbbreviationBytes c xs rest :=
  declarations_sound (fun _ _ _ _ => abbreviation_sound) ok

end Silmaril.Proofs.Dwarf.Info.Payload
