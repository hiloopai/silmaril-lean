module

public import Silmaril.Dwarf.Info.Payload.Defs
import Silmaril.Dwarf.Wire.Thms
import Silmaril.Proofs.Dwarf.Info.Payload.Fields

public section
namespace Silmaril.Proofs.Dwarf.Info.Payload

open Silmaril.Dwarf Silmaril.Dwarf.Info Silmaril.Dwarf.Info.Payload
open Wire (Cursor)

variable {c rest : Cursor} {p : Profile} {v : Version} {vendor : Bool}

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

private theorem declarations_all {α : Type} {r : List α → Read.Parser (Option α)}
    {P : α → Prop} {xs : List α}
    (step : ∀ out start x stop, r out start = .ok (some x, stop) → P x)
    (ok : Read.declarations r c = .ok (xs, rest)) : ∀ x ∈ xs, P x := by
  let item := fun (_ : Cursor) (y : Option α) (_ : Cursor) => ∀ x, y = some x → P x
  have ds : Declarations item c xs rest := declarations_sound (by
    intro out start y stop run x eq
    subst y
    exact step _ _ _ _ run) ok
  clear ok
  induction ds with
  | stop => simp
  | cons head _ ih => exact List.forall_mem_cons.mpr ⟨head _ rfl, ih⟩

theorem unsigned_field {n : Nat} (ok : Read.field Wire.uleb c = .ok (n, rest)) :
    Unsigned c n rest :=
  (Wire.uleb_iff ..).mp (field_iff.mp ok)

theorem spec_sound {out : List Spec} {s : Option Spec}
    (ok : Read.specWith vendor p v out c = .ok (s, rest)) : SpecBytes c s rest := by
  unfold Read.specWith at ok
  obtain ⟨name, mid, hn, tail⟩ := bind_iff.mp ok
  obtain ⟨form, stop, hf, eq⟩ := bind_iff.mp tail
  dsimp only at eq
  split at eq
  · rename_i zeros
    simp only [Bool.and_eq_true, beq_iff_eq] at zeros
    obtain ⟨rfl, rfl⟩ := zeros
    cases eq
    exact ⟨mid, unsigned_field hn, unsigned_field hf⟩
  · cases hh : Read.specErrorWith vendor p v out name form <;> simp only [hh] at eq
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

private theorem spec_nonzero {out : List Spec} {s : Spec}
    (ok : Read.specWith vendor p v out c = .ok (some s, rest)) : s.name ≠ 0 ∧ s.form ≠ 0 := by
  unfold Read.specWith at ok
  obtain ⟨name, mid, _, tail⟩ := bind_iff.mp ok
  obtain ⟨form, stop, _, eq⟩ := bind_iff.mp tail
  dsimp only at eq
  split at eq
  · cases eq
  · cases hh : Read.specErrorWith vendor p v out name form <;> simp only [hh] at eq
    · have nz : name ≠ 0 ∧ form ≠ 0 := by
        unfold Read.specErrorWith at hh
        split at hh
        · contradiction
        · rename_i nonzero
          simpa using nonzero
      split at eq <;> obtain ⟨ic, last, _, result⟩ := bind_iff.mp eq <;>
        cases result <;> exact nz
    · contradiction

theorem specs_sound {xs : List Spec} (ok : Read.specs p v c = .ok (xs, rest)) :
    Declarations SpecBytes c xs rest :=
  declarations_sound (fun _ _ _ _ => spec_sound) ok

private theorem abbreviation_full {out : List Abbreviation} {a : Option Abbreviation}
    (ok : Read.abbreviationWith vendor p v out c = .ok (a, rest)) :
    AbbreviationBytes c a rest ∧ ∀ x, a = some x → ∀ s ∈ x.specs, s.name ≠ 0 ∧ s.form ≠ 0 := by
  unfold Read.abbreviationWith at ok
  obtain ⟨code, i, hc, tail⟩ := bind_iff.mp ok
  dsimp only at tail
  split at tail
  · rename_i zero
    cases tail
    refine ⟨?_, by simp⟩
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
          refine ⟨?_, ?_⟩
          · have flagEq : (if flag == 1 then 1 else 0) = flag := by
              simp only [beq_iff_eq]
              split <;> omega
            refine ⟨i, j, k, by simpa using nonzero, unsigned_field hc, unsigned_field ht, ?_,
                    declarations_sound (fun _ _ _ _ => spec_sound) hs⟩
            rw [flagEq]
            exact (Wire.uint_iff ..).mp (field_iff.mp hb)
          · intro x eq
            cases eq
            exact declarations_all (fun _ _ _ _ => spec_nonzero) hs

theorem abbreviation_sound {out : List Abbreviation} {a : Option Abbreviation}
    (ok : Read.abbreviationWith vendor p v out c = .ok (a, rest)) : AbbreviationBytes c a rest :=
  (abbreviation_full ok).1

theorem abbreviations_sound {xs : List Abbreviation}
    (ok : Read.abbreviations p v c = .ok (xs, rest)) : Declarations AbbreviationBytes c xs rest :=
  declarations_sound (fun _ _ _ _ => abbreviation_sound) ok

theorem table_with {xs : List Abbreviation}
    (ok : Read.abbreviationsWith vendor p v c = .ok (xs, rest)) : TableBytes c xs rest :=
  ⟨declarations_sound (fun _ _ _ _ => abbreviation_sound) ok,
    declarations_all (fun _ _ _ _ h => (abbreviation_full h).2 _ rfl) ok⟩

theorem table_sound {xs : List Abbreviation}
    (ok : Read.abbreviations p v c = .ok (xs, rest)) : TableBytes c xs rest :=
  table_with (vendor := false) ok

private theorem code_fresh {out : List Abbreviation} {a : Abbreviation}
    (ok : Read.abbreviationWith vendor p v out c = .ok (some a, rest)) :
    a.code ∉ out.map Abbreviation.code := by
  unfold Read.abbreviationWith at ok
  obtain ⟨code, _, _, tail⟩ := bind_iff.mp ok
  dsimp only at tail
  split at tail
  · cases tail
  · split at tail
    · contradiction
    · rename_i fresh
      obtain ⟨_, _, _, tail⟩ := bind_iff.mp tail
      split at tail
      · contradiction
      · obtain ⟨_, _, _, tail⟩ := bind_iff.mp tail
        split at tail
        · contradiction
        · obtain ⟨_, _, _, result⟩ := bind_iff.mp tail
          cases result
          simpa [List.mem_map, List.any_eq_true] using fresh

private theorem declarations_distinct {α : Type} {key : α → Nat}
    {r : List α → Read.Parser (Option α)} {xs : List α}
    (fresh : ∀ {out a i j}, r out i = .ok (some a, j) → key a ∉ out.map key)
    (ok : Read.declarations r c = .ok (xs, rest)) : (xs.map key).Nodup := by
  let step : List α → Read.Parser (List α ⊕ List α) :=
    fun out => do
      match ← r out with
      | none => return .inl out.reverse
      | some x => return .inr (x :: out)
  have aux (n : Nat) (out : List α) (cur : Cursor)
      (prior : (out.map key).Nodup)
      (run : Read.scan.go step n out cur = .ok (xs, rest)) :
      (xs.map key).Nodup := by
    induction n generalizing out cur with
    | zero => contradiction
    | succ n ih =>
      rw [Read.scan.go] at run
      obtain ⟨_, _, head, tail⟩ := bind_iff.mp run
      obtain ⟨a, _, ha, eq⟩ := bind_iff.mp head
      cases a with
      | none =>
        cases eq; cases tail
        simpa [List.Nodup, List.pairwise_reverse, ne_comm] using prior
      | some a => cases eq; exact ih (a :: out) _ (List.nodup_cons.mpr ⟨fresh ha, prior⟩) tail
  exact aux (c.remaining + 1) [] c (by simp) ok

theorem codes_with {xs : List Abbreviation}
    (ok : Read.abbreviationsWith vendor p v c = .ok (xs, rest)) : (xs.map Abbreviation.code).Nodup :=
  declarations_distinct code_fresh ok

theorem codes_distinct {xs : List Abbreviation}
    (ok : Read.abbreviations p v c = .ok (xs, rest)) : (xs.map Abbreviation.code).Nodup :=
  codes_with (vendor := false) ok

end Silmaril.Proofs.Dwarf.Info.Payload
