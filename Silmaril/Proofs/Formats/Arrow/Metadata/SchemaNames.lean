module

public import Silmaril.Formats.Arrow.Metadata.Defs
import all Silmaril.Formats.Arrow.Metadata.Defs
import Silmaril.Prelude.Bytes.Thms

public section

/-! The schema-name charge of a parsed compressed-profile Schema.

When `BodyCompression.readSchema` succeeds, `schemaNameBytes` at the same
limits charges exactly the sum of the UTF-8 byte sizes of the parsed field
names. An unnamed field parses to `""` and is charged nothing. A named field
is charged its string span, which is exactly the size of the bytes the parser
decoded as UTF-8. A span shared by several fields is charged once per field,
just as each field carries its own copy of the name. -/

namespace Silmaril.Proofs.Formats.Arrow.Metadata.SchemaNames

open Silmaril Silmaril.Formats.Arrow

private theorem bindOk {ε α β : Type} {x : Except ε α} {next : α → Except ε β} {b : β} :
    (x >>= next) = .ok b ↔ ∃ a, x = .ok a ∧ next a = .ok b := by
  cases x <;> simp [bind, Except.bind]

private theorem forIn_mapM {α β ε ε' : Type} {g : α → Except ε β} {w : β → Nat}
    {F : α → Nat → Except ε' (ForInStep Nat)} :
    ∀ {l : List α} {fs : List β}, l.mapM g = .ok fs →
      (∀ a ∈ l, ∀ b, g a = .ok b → ∀ acc, F a acc = .ok (.yield (acc + w b))) →
      ∀ acc, forIn l acc F = .ok (acc + (fs.map w).sum)
  | [], fs, hm, _, acc => by
    simp [List.mapM_nil, pure, Except.pure] at hm
    subst hm
    simp [pure, Except.pure]
  | a :: l, fs, hm, step, acc => by
    rw [List.mapM_cons] at hm
    obtain ⟨b, hb, rest⟩ := bindOk.mp hm
    obtain ⟨bs, hbs, done⟩ := bindOk.mp rest
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    rw [List.forIn_cons, step a List.mem_cons_self b hb acc]
    simp only [bind, Except.bind]
    rw [forIn_mapM hbs (fun a' m => step a' (List.mem_cons_of_mem _ m)) (acc + w b)]
    simp [Nat.add_assoc]

private theorem messageParts_wf {limits : Limits} {bytes : KBytes} {parts : Nat × Table × Nat}
    (ok : messageParts limits bytes = .ok parts) : bytes.wf = true := by
  unfold messageParts at ok
  cases wf : bytes.wf
  · simp [wf, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at ok
  · rfl

private theorem primitiveSchema_wf {limits : Limits} {bytes : KBytes} {payload : Table}
    (ok : BodyCompression.primitiveSchema limits bytes = .ok payload) : bytes.wf = true := by
  unfold BodyCompression.primitiveSchema at ok
  obtain ⟨parts, partsOk, _⟩ := bindOk.mp ok
  unfold BodyCompression.compressedMessageParts at partsOk
  by_cases large : bytes.len > limits.metadataBytes
  · simp [large, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at partsOk
  · simp only [large, ite_false] at partsOk
    exact messageParts_wf (by simpa [bind, Except.bind] using partsOk)

private theorem stringSpan_inside {bytes : KBytes} {pos first count : Nat}
    (ok : stringSpan bytes pos = .ok (first, count)) : first + count < bytes.len := by
  unfold stringSpan at ok
  obtain ⟨c, _, rest⟩ := bindOk.mp ok
  obtain ⟨_, checked, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, done⟩ := bindOk.mp rest
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at done
  obtain ⟨rfl, rfl⟩ := done
  unfold check at checked
  split at checked
  · rename_i holds
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at holds
    exact holds.2
  · cases checked

private theorem fromUTF8_size {b : ByteArray} {s : String} (ok : String.fromUTF8? b = some s) :
    s.utf8ByteSize = b.size := by
  unfold String.fromUTF8? at ok
  split at ok
  · cases ok; simp [String.utf8ByteSize_ofByteArray]
  · cases ok

private theorem stringAt_size {bytes : KBytes} (wf : bytes.wf = true) {pos : Nat}
    {name : String} (ok : stringAt bytes pos = .ok name) :
    ∃ span, stringSpan bytes pos = .ok span ∧ name.utf8ByteSize = span.2 := by
  unfold stringAt at ok
  obtain ⟨⟨first, count⟩, spanOk, rest⟩ := bindOk.mp ok
  refine ⟨(first, count), spanOk, ?_⟩
  have inside := stringSpan_inside spanOk
  cases decoded : String.fromUTF8? (bytes.slice first count).toByteArray with
  | none => simp [decoded, throw, throwThe, MonadExceptOf.throw] at rest
  | some decodedName =>
    simp only [decoded, pure, Except.pure, Except.ok.injEq] at rest
    subst rest
    rw [fromUTF8_size decoded]
    show (bytes.slice first count).toList.toArray.size = count
    rw [List.size_toArray, KBytes.length_toList _ (KBytes.wf_slice _ _ _ wf (by omega)),
      KBytes.len_slice]

/-- The parsed field's name comes from slot 0 of its table: absent gives `""`,
present gives the decoded string at that reference. -/
private theorem field_name {bytes : KBytes} {pos : Nat} {f : Field}
    (ok : field bytes pos = .ok f) :
    ∃ value, table bytes pos = .ok value ∧
      ((reference bytes value 0 = .ok none ∧ f.name = "") ∨
        ∃ name, reference bytes value 0 = .ok (some name) ∧ stringAt bytes name = .ok f.name) := by
  unfold field fieldWith at ok
  obtain ⟨value, hv, rest⟩ := bindOk.mp ok
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨name, hname, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, rest⟩ := bindOk.mp rest
  obtain ⟨_, _, done⟩ := bindOk.mp rest
  simp only [pure, Except.pure, Except.ok.injEq] at done
  subst done
  refine ⟨value, hv, ?_⟩
  unfold string at hname
  obtain ⟨opt, hopt, ret⟩ := bindOk.mp hname
  simp only [pure, Except.pure, Except.ok.injEq] at ret
  unfold optionalString at hopt
  obtain ⟨slot, hslot, mapped⟩ := bindOk.mp hopt
  cases slot with
  | none =>
    simp [Option.mapM, pure, Except.pure] at mapped
    subst mapped
    exact .inl ⟨hslot, ret.symm⟩
  | some q =>
    cases hq : stringAt bytes q with
    | error e => simp [Option.mapM, hq, Functor.map, Except.map] at mapped
    | ok decoded =>
      simp [Option.mapM, hq, Functor.map, Except.map] at mapped
      subst mapped
      exact .inr ⟨q, hslot, by simpa [← ret] using hq⟩

theorem schemaNameBytes_of_readSchema {limits : Limits} {bytes : KBytes}
    {fields : List Field}
    (ok : BodyCompression.readSchema limits bytes = .ok fields) :
    BodyCompression.schemaNameBytes limits bytes =
      .ok (fields.map (·.name.utf8ByteSize)).sum := by
  unfold BodyCompression.readSchema at ok
  obtain ⟨payload, primitive, rest⟩ := bindOk.mp ok
  have wf := primitiveSchema_wf primitive
  unfold schemaWith at rest
  obtain ⟨⟨endian, parsed⟩, withOk, done⟩ := bindOk.mp rest
  obtain ⟨⟨e, first, count⟩, fieldsOk, mapped⟩ := bindOk.mp withOk
  obtain ⟨fs, mapOk, ret⟩ := bindOk.mp mapped
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ret done
  obtain ⟨-, rfl⟩ := ret
  subst done
  unfold BodyCompression.schemaNameBytes BodyCompression.schemaNameBytesAt
  simp only [primitive, fieldsOk, bind, Except.bind]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one,
    ← List.range_eq_range']
  rw [forIn_mapM (w := fun f : Field => f.name.utf8ByteSize) mapOk ?step 0]
  · simp [pure, Except.pure]
  case step =>
    intro index _ f gf acc
    obtain ⟨pos, hp, fieldOk⟩ := bindOk.mp gf
    obtain ⟨value, hv, named⟩ := field_name fieldOk
    rcases named with ⟨hr, empty⟩ | ⟨name, hr, hs⟩
    · simp [hp, hv, hr, empty, pure, Except.pure]
    · obtain ⟨span, hspan, size⟩ := stringAt_size wf hs
      simp [hp, hv, hr, hspan, size, pure, Except.pure]

end Silmaril.Proofs.Formats.Arrow.Metadata.SchemaNames
