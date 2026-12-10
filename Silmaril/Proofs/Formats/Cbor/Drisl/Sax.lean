module

public import Silmaril.Formats.Cbor.Drisl.Sax.Defs
import Silmaril.Formats.Cbor.Drisl.Model.Thms

public section

namespace Silmaril.Proofs.Formats.Cbor.Drisl.Sax

open Silmaril.Formats Silmaril.Formats.Cbor Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Cbor.Drisl.Sax

variable {N L : Type} (num : CborCodec N) (cid : CidCodec L)

theorem feed_append (s : State) (es fs : List Cbor.Event) :
    feed num cid s (es ++ fs) = (do
      let (t, a) ← feed num cid s es
      let (u, b) ← feed num cid t fs
      some (u, a ++ b)) := by
  induction es generalizing s with
  | nil => simp [feed]
  | cons e es ih =>
    simp only [List.cons_append, feed, ih]
    cases step num cid s e with
    | none => rfl
    | some p =>
      cases h : feed num cid p.1 es <;> simp [h, Option.bind_assoc, List.append_assoc]

private theorem items_arity (xs : List Value) (t : Drisl.Events.Tree N L .arr)
    (h : readItems? num cid xs = some t) : Drisl.Events.arity t = xs.length := by
  induction xs generalizing t with
  | nil => cases Option.some.inj h; rfl
  | cons v vs ih =>
    simp [readItems?, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, h, rfl⟩ := h
    simp [Drisl.Events.arity, ih _ h]

private theorem entries_arity (xs : List (Value × Value)) (t : Drisl.Events.Tree N L .obj)
    (h : readEntries? num cid xs = some t) : Drisl.Events.arity t = xs.length := by
  induction xs generalizing t with
  | nil => cases Option.some.inj h; rfl
  | cons pair vs ih =>
    obtain ⟨k, v⟩ := pair
    cases k <;> simp [readEntries?, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, h, rfl⟩ := h
    simp [Drisl.Events.arity, ih _ h]

private theorem feed_item (n k : Nat) (s : State) (v : Value) :
    feed num cid (.items n (k+1) s) v.toEvents =
      feed num cid (.value (.items n k s)) v.toEvents := by
  cases v <;> simp [Value.toEvents, feed, step]

private def ordered (prev : Option (List UInt8)) (xs : List (Value × Value)) :=
  strictlySorted (prev.toList ++ xs.map (fun p => p.1.encode))

private theorem ordered_cons (prev : Option (List UInt8)) (k v : Value)
    (xs : List (Value × Value)) :
    ordered prev ((k,v) :: xs) =
      (prev.all (lexLt · k.encode) && ordered (some k.encode) xs) := by
  cases prev <;> simp [ordered, strictlySorted]

private theorem feed_tag (tags : RejectsTags num) (s : State) (n : Nat) (v : Value) :
    feed num cid (.value s) (Value.tag n v).toEvents =
      (readCborLeaf? num cid (.tag n v)).map fun x => (s, [.scalar x]) := by
  unfold RejectsTags at tags
  by_cases hn : n = 42
  · subst n
    cases v <;> simp [Value.toEvents, feed, step, startValue, readCborLeaf?, tags]
    rename_i bytes
    cases bytes with
    | nil => simp [tags]
    | cons b bs =>
      by_cases hb : b = 0 <;> simp [hb, tags, Option.map_map, Function.comp_def]
  · simp [Value.toEvents, feed, step, startValue, hn, readCborLeaf?, tags]

mutual

private theorem feed_value (tags : RejectsTags num) (s : State) (v : Value) :
    feed num cid (.value s) v.toEvents =
      if canonicalMaps v then (readModel? num cid v).map fun t => (s, Drisl.Events.emit t)
      else none := by
  cases v with
  | array xs =>
    simp [Value.toEvents, feed, step, startValue, feed_append,
      canonicalMaps, readModel?, feed_items tags]
    cases canonicalItems xs <;> cases h : readItems? num cid xs <;>
      simp [Drisl.Events.emit]
    exact (items_arity num cid _ _ h).symm
  | map xs =>
    simp [Value.toEvents, feed, step, startValue, feed_append,
      canonicalMaps, readModel?, feed_entries tags, ordered]
    cases strictlySorted (xs.map fun p => p.1.encode) <;> cases canonicalEntries xs <;>
      cases h : readEntries? num cid xs <;>
      simp [Drisl.Events.emit]
    exact (entries_arity num cid _ _ h).symm
  | tag n v =>
    simp [feed_tag num cid tags, canonicalMaps, readModel?, Drisl.Events.emit,
      Option.map_map, Function.comp_def]
  | uint _ | nint _ | bytes _ | text _ | simple _ | float _ _ =>
    simp [Value.toEvents, feed, step, startValue, leaf, canonicalMaps, readModel?,
      Drisl.Events.emit, Option.map_map, Function.comp_def]

private theorem feed_items (tags : RejectsTags num) (s : State) (n : Nat) (xs : List Value) :
    feed num cid (.items n xs.length s) (listEvents xs) =
      if canonicalItems xs then
        (readItems? num cid xs).map fun t => (.items n 0 s, Drisl.Events.emit t)
      else none := by
  cases xs with
  | nil => rfl
  | cons v vs =>
    simp [listEvents, feed_append, feed_item, feed_value tags,
      canonicalItems, readItems?]
    cases canonicalMaps v <;> cases readModel? num cid v <;> simp [feed_items tags]
    cases canonicalItems vs <;> cases readItems? num cid vs <;> simp [Drisl.Events.emit]

private theorem feed_entries (tags : RejectsTags num) (s : State) (n : Nat)
    (prev : Option (List UInt8)) (xs : List (Value × Value)) :
    feed num cid (.fields n xs.length prev s) (mapEvents xs) =
      if ordered prev xs && canonicalEntries xs then
        (readEntries? num cid xs).map fun t => (.endMap n s, Drisl.Events.emit t)
      else none := by
  cases xs with
  | nil => cases prev <;> rfl
  | cons pair vs =>
    obtain ⟨k, v⟩ := pair
    cases k <;> simp [mapEvents, Value.toEvents, feed, step, State.fields.eq_2, readEntries?]
    rename_i b
    simp only [ordered_cons, canonicalEntries]
    cases String.fromUTF8? b.toByteArray <;> cases prev.all (lexLt · (Value.text b).encode) <;>
      simp [feed_append, feed_value tags]
    cases canonicalMaps v <;> cases readModel? num cid v <;> simp [feed_entries tags]
    cases ordered (some (Value.text b).encode) vs <;> cases canonicalEntries vs <;>
      cases readEntries? num cid vs <;> simp [Drisl.Events.emit]

end

theorem translate_toEvents (tags : RejectsTags num) (v : Value) :
    translate num cid v.toEvents =
      if canonicalMaps v then (interpretCbor? num cid v).map Drisl.Events.emit else none := by
  unfold translate initial
  rw [feed_value num cid tags]
  by_cases sorted : canonicalMaps v = true
  · rw [interpret_of_sorted num cid v sorted]
    cases readModel? num cid v <;> simp [sorted]
  · simp [sorted]

end Silmaril.Proofs.Formats.Cbor.Drisl.Sax
