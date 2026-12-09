module

public import Silmaril.Formats.Cbor.Events.Definite.Defs
import Silmaril.Formats.Cbor.Events.Thms

/-! # The continuation language of the definite event stack -/

public section

namespace Silmaril.Proofs.Formats.Cbor.Events.Definite

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Events.Definite

theorem run_append (s : Stack) (xs ys : List Event) :
    run s (xs ++ ys) = (run s xs).bind (fun t => run t ys) :=
  List.foldlM_append

theorem run_cons (s : Stack) (e : Event) (es : List Event) :
    run s (e :: es) = (step s e).bind (fun t => run t es) := rfl

theorem run_nil (s : Stack) : run s [] = some s := rfl

mutual

theorem run_value (v : Value) (hv : v.Encodable) (k : Nat) (s : Stack) :
    run (.items k s) v.toEvents = some (slots k s) := by
  cases v with
  | tag n v =>
    simp only [Value.Encodable, Nat.reducePow] at hv
    simp [Value.toEvents, run_cons, step, Event.Bounded, hv.1, run_value v hv.2]
  | array xs =>
    simp only [Value.Encodable, Nat.reducePow] at hv
    simp [Value.toEvents, run_cons, step, Event.Bounded, hv.1, run_append,
      run_list xs hv.2, run_nil]
  | map xs =>
    simp only [Value.Encodable, Nat.reducePow] at hv
    simp [Value.toEvents, run_cons, step, Event.Bounded, hv.1, run_append,
      run_map xs hv.2, run_nil]
  | _ =>
    simp only [Value.Encodable, Nat.reducePow] at hv
    simp [Value.toEvents, run_cons, step, Event.Bounded, hv, run_nil]

theorem run_list (xs : List Value) (h : ListEncodable xs) (s : Stack) :
    run (slots xs.length s) (listEvents xs) = some s := by
  cases xs with
  | nil => rfl
  | cons v vs =>
    simp [listEvents, slots.eq_2, run_append, run_value v h.1, run_list vs h.2]

theorem run_map (xs : List (Value × Value)) (h : MapEncodable xs) (s : Stack) :
    run (slots (2 * xs.length) s) (mapEvents xs) = some s := by
  cases xs with
  | nil => rfl
  | cons kv vs =>
    obtain ⟨k, v⟩ := kv
    simp [mapEvents, Nat.mul_succ, slots.eq_2, run_append, run_value k h.1,
      run_value v h.2.1, run_map vs h.2.2]

end

/-- Each slot denotes one encodable tree, each end a literal event. -/
private inductive Fits : Stack → List Event → Prop
  | done : Fits .done []
  | items {k s es} (v : Value) : v.Encodable → Fits (slots k s) es →
      Fits (.items k s) (v.toEvents ++ es)
  | array {n s es} : Fits s es → Fits (.endArray n s) (.endArray (some n) :: es)
  | map {n s es} : Fits s es → Fits (.endMap n s) (.endMap (some n) :: es)

private theorem fits_list (n : Nat) {s es} (h : Fits (slots n s) es) :
    ∃ xs rest, xs.length = n ∧ ListEncodable xs ∧ Fits s rest ∧ es = listEvents xs ++ rest := by
  induction n generalizing es with
  | zero => exact ⟨[], es, rfl, trivial, h, rfl⟩
  | succ n ih =>
    cases h with
    | items v hv ht =>
      obtain ⟨xs, rest, hl, hx, hr, rfl⟩ := ih ht
      exact ⟨v :: xs, rest, by simp [hl], ⟨hv, hx⟩, hr, by simp [listEvents]⟩

private theorem fits_pairs (n : Nat) {s es} (h : Fits (slots (2 * n) s) es) :
    ∃ xs rest, xs.length = n ∧ MapEncodable xs ∧ Fits s rest ∧ es = mapEvents xs ++ rest := by
  induction n generalizing es with
  | zero => exact ⟨[], es, rfl, trivial, h, rfl⟩
  | succ n ih =>
    cases h with
    | items k hk ht =>
      cases ht with
      | items v hv ht =>
        obtain ⟨xs, rest, hl, hx, hr, rfl⟩ := ih ht
        exact ⟨(k, v) :: xs, rest, by simp [hl], ⟨hk, hv, hx⟩, hr, by simp [mapEvents]⟩

private theorem fits_step {s t e es} (hs : step s e = some t) (ht : Fits t es) :
    Fits s (e :: es) := by
  cases s with
  | done => contradiction
  | endArray n s =>
    simp [step] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact .array ht
  | endMap n s =>
    simp [step] at hs
    obtain ⟨rfl, rfl⟩ := hs
    exact .map ht
  | items k s =>
    simp only [step] at hs
    split at hs
    next hb =>
      cases e with
      | uint n => cases hs; exact .items (.uint n) hb ht
      | nint n => cases hs; exact .items (.nint n) hb ht
      | bytes b => cases hs; exact .items (.bytes b) hb ht
      | text b => cases hs; exact .items (.text b) hb ht
      | simple n => cases hs; exact .items (.simple n) hb ht
      | float w b => cases hs; exact .items (.float w b) hb ht
      | tag n =>
        cases hs
        cases ht with
        | items v hv hr => exact .items (.tag n v) ⟨hb, hv⟩ hr
      | beginArray len =>
        cases len with
        | none => contradiction
        | some n =>
          cases hs
          obtain ⟨xs, rest, rfl, hx, hr, rfl⟩ := fits_list n ht
          cases hr with
          | array hr =>
            simpa [Value.toEvents] using Fits.items (k := k) (.array xs) ⟨hb, hx⟩ hr
      | beginMap len =>
        cases len with
        | none => contradiction
        | some n =>
          cases hs
          obtain ⟨xs, rest, rfl, hx, hr, rfl⟩ := fits_pairs n ht
          cases hr with
          | map hr =>
            simpa [Value.toEvents] using Fits.items (k := k) (.map xs) ⟨hb, hx⟩ hr
      | _ => contradiction
    next => contradiction

private theorem fits_run {s es} (h : run s es = some .done) : Fits s es := by
  induction es generalizing s with
  | nil => cases h; exact .done
  | cons e es ih =>
    rw [run_cons, Option.bind_eq_some_iff] at h
    obtain ⟨t, hs, ht⟩ := h
    exact fits_step hs (ih ht)

theorem valid_iff (es : List Event) :
    valid es = true ↔ ∃ v : Value, v.Encodable ∧ es = v.toEvents := by
  rw [valid, decide_eq_true_eq]
  constructor
  · intro h
    cases fits_run h with
    | items v hv ht =>
      cases ht
      exact ⟨v, hv, List.append_nil _⟩
  · rintro ⟨v, hv, rfl⟩
    exact run_value v hv 0 .done

theorem ofEvents_iff (es : List Event) (v : Value) :
    ofEvents es = some v ↔ v.Encodable ∧ es = v.toEvents := by
  unfold ofEvents
  by_cases h : valid es = true
  · obtain ⟨u, hu, rfl⟩ := (valid_iff es).1 h
    rw [ite_eq_left h, encodeEvents_toEvents, decode_encode u hu, Option.some.injEq]
    refine ⟨fun e => e ▸ ⟨hu, rfl⟩, fun ⟨hv, e⟩ => encode_injective hu hv ?_⟩
    rw [← encodeEvents_toEvents, e, encodeEvents_toEvents]
  · rw [ite_eq_right h]
    exact ⟨by simp, fun hv => (h ((valid_iff es).2 ⟨v, hv⟩)).elim⟩

end Silmaril.Proofs.Formats.Cbor.Events.Definite

end
