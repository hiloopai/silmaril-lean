module

public import Silmaril.Formats.Cbor.Sax.Defs
import Silmaril.Formats.Cbor.Events.Definite.Thms
import Silmaril.Formats.Cbor.Sax.Token.Thms
import Silmaril.Formats.Parser.Event.Incremental.Thms

/-! # Conformance of the byte machine to the definite event stack -/

public section

namespace Silmaril.Proofs.Formats.Cbor.Sax

open Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Sax
open Silmaril.Formats.Cbor.Events
open Silmaril.Formats.Cbor.Events.Definite (Stack)
open Silmaril.Formats.Parser.Event (Machine)

private theorem encode_cons (e : Event) (es : List Event) :
    encodeEvents (e :: es) = e.encode ++ encodeEvents es := rfl

theorem drain_spec (s : Stack) :
    Definite.run s (drain s).2 = some (drain s).1 ∧ encodeEvents (drain s).2 = [] := by
  induction s with
  | done | items => exact ⟨rfl, rfl⟩
  | endArray n s ih | endMap n s ih =>
    simpa [drain, Definite.run_cons, Definite.step, encode_cons, Event.encode] using ih

private theorem step_spec {s b t es} (h : step s b = (.ok t, es)) :
    Definite.run s.stack es = some t.stack ∧
    encodeEvents es ++ (Token.Progress.more t.scanner).bytes =
      (Token.Progress.more s.scanner).bytes ++ [b] := by
  unfold step at h
  split at h
  · simp at h
  split at h
  · simp at h
  next p hr =>
    cases h
    exact ⟨rfl, Token.step_bytes hr⟩
  next e hr =>
    unfold commit at h
    split at h
    · simp at h
    next u hu =>
      cases h
      obtain ⟨hd, he⟩ := drain_spec u
      refine ⟨by simp [Definite.run_cons, hu, hd], ?_⟩
      simpa [encode_cons, he, Token.Progress.bytes] using Token.step_bytes hr

private theorem feed_cons (s : State) (b : UInt8) (bs : List UInt8) :
    machine.feed (.ok s) (b :: bs) =
      let p := step s b
      let q := machine.feed p.1 bs
      (q.1, p.2 ++ q.2) := rfl

theorem feed_spec {s bs t es} (h : machine.feed (.ok s) bs = (.ok t, es)) :
    Definite.run s.stack es = some t.stack ∧
    encodeEvents es ++ (Token.Progress.more t.scanner).bytes =
      (Token.Progress.more s.scanner).bytes ++ bs := by
  induction bs generalizing s es with
  | nil => cases h; simp [encodeEvents]
  | cons b bs ih =>
    rw [feed_cons] at h
    generalize hp : step s b = p at h
    obtain ⟨status, pre⟩ := p
    cases status with
    | error err => simp at h
    | ok u =>
      dsimp only at h
      generalize hq : machine.feed (.ok u) bs = q at h
      obtain ⟨result, rest⟩ := q
      cases h
      obtain ⟨h1, h2⟩ := step_spec hp
      obtain ⟨h3, h4⟩ := ih hq
      refine ⟨by simp [Definite.run_append, h1, h3], ?_⟩
      rw [encodeEvents_append, List.append_assoc, h4, ← List.append_assoc, h2]
      simp

theorem parse_eq_some_iff (bs : List UInt8) (es : List Event) :
    parse bs = some es ↔ machine.feed (.ok initial) bs = (.ok ⟨.done, .start⟩, es) := by
  rw [parse, Machine.parse?_eq_some_iff, Machine.run]
  change machine.complete (machine.feed (.ok initial) bs) = _ ↔ _
  obtain ⟨status, out⟩ := machine.feed (.ok initial) bs
  cases status with
  | error err => simp [Machine.complete]
  | ok s =>
    simp only [Machine.complete, machine, finish]
    split <;> simp_all

/-- Starting with any partial token, feed up to its last byte. -/
theorem feed_token {s : Stack} (hs : s ≠ .done)
    {p bs e} (h : Token.read (.more p) bs = some (.token e)) :
    machine.feed (.ok ⟨s, p⟩) bs = commit s e := by
  induction bs generalizing p with
  | nil => cases h
  | cons b bs ih =>
    change (Token.step p b).bind (fun q => Token.read q bs) = _ at h
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.mp h
    rw [feed_cons]
    cases q with
    | more r => simpa [step, hs, hq] using ih hr
    | token f =>
      cases bs with
      | nil => cases hr; simp [step, hs, hq]
      | cons b bs => contradiction

private theorem slot_token {k s e t} (h : Definite.step (.items k s) e = some t) :
    Token.IsToken e ∧ e.Bounded := by
  simp only [Definite.step] at h
  split at h
  next hb =>
    refine ⟨?_, hb⟩
    split at h <;> trivial
  next => contradiction

/-- A stack may require several ends before any byte can be read. They
are exactly the prefix already emitted by the preceding commit. -/
private theorem replay {s es} (h : Definite.run s es = some .done) :
    ∃ rest, es = (drain s).2 ++ rest ∧
      machine.feed (.ok ⟨(drain s).1, .start⟩) (encodeEvents es) =
        (.ok ⟨.done, .start⟩, rest) := by
  induction es generalizing s with
  | nil => cases h; exact ⟨[], rfl, rfl⟩
  | cons e es ih =>
    rw [Definite.run_cons, Option.bind_eq_some_iff] at h
    obtain ⟨t, ht, hr⟩ := h
    obtain ⟨rest, he, hf⟩ := ih hr
    cases s with
    | done => contradiction
    | endArray n s | endMap n s =>
      simp [Definite.step] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact ⟨rest, by simp [drain, he], by simpa [drain, encode_cons, Event.encode] using hf⟩
    | items k s =>
      obtain ⟨htok, hb⟩ := slot_token ht
      have hp := feed_token (s := .items k s) (by simp) (Token.read_encode e htok hb)
      refine ⟨e :: es, rfl, ?_⟩
      change machine.feed (.ok ⟨.items k s, .start⟩) _ = _
      rw [encode_cons, Machine.feed_append, hp]
      simp only [commit, ht, hf, List.cons_append, ← he]

theorem parse_events_iff (bs : List UInt8) (es : List Event) :
    parse bs = some es ↔ Definite.valid es = true ∧ bs = encodeEvents es := by
  rw [parse_eq_some_iff, Definite.valid, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨hs, hw⟩ := feed_spec h
    exact ⟨hs, by simpa [Token.Progress.bytes, initial] using hw.symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨rest, he, hf⟩ := replay h
    change es = rest at he
    subst rest
    exact hf

theorem parse_iff {w : List UInt8} {es : List Event} :
    parse w = some es ↔ ∃ v : Value, v.Encodable ∧ w = v.encode ∧ es = v.toEvents := by
  rw [parse_events_iff, Definite.valid_iff]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, encodeEvents_toEvents v, rfl⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    exact ⟨⟨v, hv, rfl⟩, (encodeEvents_toEvents v).symm⟩

theorem run_append_complete {w es} (h : parse w = some es) (b : UInt8) (bs : List UInt8) :
    machine.run (w ++ b :: bs) = (.error .trailingData, es) := by
  have hf := (parse_eq_some_iff _ _).mp h
  change machine.complete (machine.feed (.ok initial) (w ++ b :: bs)) = _
  simp [Machine.feed_append, hf, feed_cons, step, Machine.complete]

theorem run_incomplete {w s es} (h : machine.feed (.ok initial) w = (.ok s, es))
    (hs : s ≠ ⟨.done, .start⟩) : machine.run w = (.error .unexpectedEof, es) := by
  change machine.complete (machine.feed (.ok initial) w) = _
  rw [h]
  simp [Machine.complete, machine, finish, hs]

end Silmaril.Proofs.Formats.Cbor.Sax

end
