module

public import Silmaril.Formats.Cbor.Sax.Defs
public import Silmaril.Formats.Cbor.Sax.Token.Thms
public import Silmaril.Formats.Cbor.Events.Definite.Thms
public import Silmaril.Formats.Parser.Event.Incremental.Thms
import Silmaril.Proofs.Formats.Cbor.Sax.Parse

/-! # From byte prefixes to complete CBOR event streams -/

public section

namespace Silmaril.Formats.Cbor.Sax

open Events.Definite (Stack)

/-- Synthetic ends consume no bytes and advance the validator to the returned stack. -/
theorem drain_spec (s : Stack) :
    Events.Definite.run s (drain s).2 = some (drain s).1 ∧ encodeEvents (drain s).2 = [] :=
  Silmaril.Proofs.Formats.Cbor.Sax.drain_spec s

/-- A token is delivered on its last byte without waiting for the rest of the item. -/
theorem feed_token {s : Stack} (hs : s ≠ .done)
    {p bs e} (h : Token.read (.more p) bs = some (.token e)) :
    machine.feed (.ok ⟨s, p⟩) bs = commit s e :=
  Silmaril.Proofs.Formats.Cbor.Sax.feed_token hs h

/-- The emitted events advance the structural stack. Their bytes and the
unfinished token account exactly for the previous partial token and the chunk. -/
theorem feed_spec {s bs t es} (h : machine.feed (.ok s) bs = (.ok t, es)) :
    Events.Definite.run s.stack es = some t.stack ∧
    encodeEvents es ++ (Token.Progress.more t.scanner).bytes =
      (Token.Progress.more s.scanner).bytes ++ bs :=
  Silmaril.Proofs.Formats.Cbor.Sax.feed_spec h

theorem parse_eq_some_iff (bs : List UInt8) (es : List Event) :
    parse bs = some es ↔ machine.feed (.ok initial) bs = (.ok ⟨.done, .start⟩, es) :=
  Silmaril.Proofs.Formats.Cbor.Sax.parse_eq_some_iff bs es

theorem run_incomplete {w s es} (h : machine.feed (.ok initial) w = (.ok s, es))
    (hs : s ≠ ⟨.done, .start⟩) : machine.run w = (.error .unexpectedEof, es) :=
  Silmaril.Proofs.Formats.Cbor.Sax.run_incomplete h hs

theorem run_append_complete {w es} (h : parse w = some es) (b : UInt8) (bs : List UInt8) :
    machine.run (w ++ b :: bs) = (.error .trailingData, es) :=
  Silmaril.Proofs.Formats.Cbor.Sax.run_append_complete h b bs

/-- Exact conformance to the event checker and its preferred byte encoding. -/
theorem parse_events_iff (bs : List UInt8) (es : List Event) :
    parse bs = some es ↔ Events.Definite.valid es = true ∧ bs = encodeEvents es :=
  Silmaril.Proofs.Formats.Cbor.Sax.parse_events_iff bs es

/-- Exact conformance to the definite AST codec on the image of its encoder. -/
theorem parse_iff {w : List UInt8} {es : List Event} :
    parse w = some es ↔ ∃ v : Value, v.Encodable ∧ w = v.encode ∧ es = v.toEvents :=
  Silmaril.Proofs.Formats.Cbor.Sax.parse_iff

theorem parse_encode (v : Value) (hv : v.Encodable) : parse v.encode = some v.toEvents :=
  parse_iff.mpr ⟨v, hv, rfl, rfl⟩

theorem decodeEvents_of_parse {w es} (h : parse w = some es) : decodeEvents w = some es := by
  obtain ⟨hv, rfl⟩ := (parse_events_iff _ _).mp h
  exact decodeEvents_encode (Events.Definite.itemEv_of_valid hv)

theorem decode_of_parse {w es} (h : parse w = some es) :
    decode w = Events.Definite.ofEvents es := by
  obtain ⟨v, hv, rfl, rfl⟩ := parse_iff.mp h
  rw [decode_encode v hv, Events.Definite.ofEvents_toEvents v hv]

end Silmaril.Formats.Cbor.Sax

end
