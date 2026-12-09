module

public import Silmaril.Formats.Rasl.Defs
public import Silmaril.Formats.Cbor.Drisl.Cid.Thms
public import Silmaril.Proofs.Formats.Rasl.Chars
public import Silmaril.Proofs.Formats.Rasl.Url

@[expose] public section

/-! The canonical rendering of a RASL URL parses back to it. -/

namespace Silmaril.Proofs.Formats.Rasl

open Silmaril.Formats.Cbor.Drisl
open Silmaril.Formats.Rasl
open Silmaril.Formats.Rasl.Url
open Silmaril.Proofs.Formats.Rasl.Url

/-- Every character of `renderHints` is a character of `hint=`, `&`, or a hint character. -/
theorem forall_renderHints {P : Char → Prop} (literal : ∀ c ∈ "hint=".toList, P c) (amp : P '&')
    (hint : ∀ c, Host.isHintChar c = true → P c) :
    ∀ {hints : List Hint}, ∀ c ∈ renderHints hints, P c
  | [], c, h => by simp [renderHints] at h
  | [h0], c, h => by
    simp only [renderHints, List.mem_append] at h
    rcases h with h | h
    · exact literal c h
    · exact hint c (hintChar_of_valid h0.property c h)
  | h0 :: h1 :: rest, c, h => by
    simp only [renderHints, List.mem_append, List.mem_cons] at h
    rcases h with (h | h) | h | h
    · exact literal c h
    · exact hint c (hintChar_of_valid h0.property c h)
    · exact h ▸ amp
    · exact forall_renderHints literal amp hint (hints := h1 :: rest) c h

/-- The query of a rendered URL. -/
def renderedQuery (hints : List Hint) : Option (List Char) :=
  match hints with
  | [] => none
  | hints => some (renderHints hints)

theorem rasl_toList : "rasl://".toList = ['r', 'a', 's', 'l', ':', '/', '/'] := by decide

theorem hint_toList : "hint=".toList = ['h', 'i', 'n', 't', '='] := by decide

/-- The characters of a rendered CID. -/
abbrev cidText (cid : Cid .dasl) : List Char := ((Cid.codec .dasl).render cid).toList

theorem cidFacts (cid : Cid .dasl) : ∀ c ∈ cidText cid, CidCharFacts c :=
  fun c h => cidCharFacts (cidChar_render cid c h)

theorem splitScheme_rasl (rest : List Char) :
    splitScheme ("rasl://".toList ++ rest) = some ("rasl".toList, '/' :: '/' :: rest) := by
  rw [rasl_toList]
  simp [splitScheme, takeScheme, isAsciiAlpha, isSchemeChar, isAsciiDigit, asciiLower]

theorem parseAuthority_cid (scheme : List Char) (cid : Cid .dasl) :
    parseAuthority scheme (cidText cid) = .ok ⟨none, cidText cid, none⟩ := by
  have facts := cidFacts cid
  have head : (cidText cid).head? ≠ some '[' := by
    intro h
    exact (facts '[' (List.mem_of_head? h)).2.2.2.2.2.2.1 rfl
  unfold parseAuthority
  rw [splitLast_of_not_mem (fun c h => (facts c h).2.2.2.2.1)]
  simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ite_false]
  rw [splitFirst_of_not_mem (fun c h => (facts c h).2.2.2.2.2.1)]
  have forbidden : (cidText cid).any isForbiddenHostCodePoint = false := by
    simpa [List.any_eq_false] using fun c h => (facts c h).2.2.2.2.2.2.2.1
  have encode : percentEncode inC0ControlSet (cidText cid) = cidText cid :=
    percentEncode_of_forall (fun c h => (facts c h).2.2.2.2.2.2.2.2)
  simp [head, opaqueHost, forbidden, encode, parsePort]

theorem asciiBytes_append (a b : List Char) :
    asciiBytes (a ++ b) = asciiBytes a ++ asciiBytes b := List.map_append

theorem hintBytes (hint : Hint) :
    ∀ x ∈ asciiBytes hint.val, x ≠ 0x26 ∧ x ≠ 0x2B ∧ x ≠ 0x25 ∧ x ≠ 0x3D ∧ x < 0x80 := by
  intro x hx
  simp only [asciiBytes, List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  have := hintCharFacts (hintChar_of_valid hint.property c hc)
  refine ⟨this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2.1, ?_, this.2.2.2.2.2.2.1⟩
  intro e
  have hint := hintChar_of_valid hint.property c hc
  have small := isHintChar_toNat hint
  have : ∀ n : Fin 128, Host.isHintChar (Char.ofNat n.val) = true →
      (Char.ofNat n.val).toNat.toUInt8 ≠ 0x3D := by decide
  exact this ⟨c.toNat, small⟩ (by rwa [Char.ofNat_toNat]) (by rwa [Char.ofNat_toNat])

theorem asciiChars_asciiBytes (hint : Hint) : asciiChars (asciiBytes hint.val) = hint.val := by
  simp only [asciiChars, asciiBytes, List.map_map]
  conv => rhs; rw [← List.map_id hint.val]
  apply List.map_congr_left
  intro c hc
  exact (hintCharFacts (hintChar_of_valid hint.property c hc)).2.2.2.2.2.2.2

theorem hintPiece (hint : Hint) :
    asciiBytes ("hint=".toList ++ hint.val) = asciiBytes "hint".toList ++ 0x3D :: asciiBytes hint.val := by
  rw [asciiBytes_append, hint_toList, show "hint".toList = ['h', 'i', 'n', 't'] by decide]
  rfl

theorem splitAll_renderHints :
    ∀ {hints : List Hint}, hints ≠ [] →
      splitAll (0x26 : UInt8) (asciiBytes (renderHints hints)) =
        hints.map (fun hint => asciiBytes ("hint=".toList ++ hint.val))
  | [], h => absurd rfl h
  | [hint], _ => by
    simp only [renderHints, List.map_cons, List.map_nil]
    apply splitAll_of_not_mem
    rw [hintPiece]
    intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · revert x; decide
    · decide
    · exact (hintBytes hint x hx).1
  | hint :: next :: rest, _ => by
    simp only [renderHints, List.map_cons]
    rw [show "hint=".toList ++ hint.val ++ '&' :: renderHints (next :: rest) =
      ("hint=".toList ++ hint.val) ++ '&' :: renderHints (next :: rest) by simp]
    rw [asciiBytes_append, show asciiBytes ('&' :: renderHints (next :: rest)) =
      0x26 :: asciiBytes (renderHints (next :: rest)) by rfl]
    rw [splitAll_append_cons, splitAll_renderHints (hints := next :: rest) (by simp)]
    · rfl
    · rw [hintPiece]
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with hx | rfl | hx
      · revert x; decide
      · decide
      · exact (hintBytes hint x hx).1

theorem formTuple_hint (hint : Hint) :
    formTuple (asciiBytes ("hint=".toList ++ hint.val)) = (asciiBytes "hint".toList, asciiBytes hint.val) := by
  rw [hintPiece]
  unfold formTuple
  rw [splitFirst_append_cons (by decide)]
  have plus : ∀ xs : List UInt8, (∀ x ∈ xs, x ≠ 0x2B) →
      xs.map (fun b => if b == 0x2B then 0x20 else b) = xs := by
    intro xs h
    conv => rhs; rw [← List.map_id xs]
    exact List.map_congr_left (fun x hx => by simp [h x hx])
  simp only [Option.getD_some]
  rw [plus _ (by decide), plus _ (fun x hx => (hintBytes hint x hx).2.1),
    percentDecode_of_not_mem (fun x hx => (hintBytes hint x hx).2.2.1)]
  rw [percentDecode_of_not_mem (by decide)]

theorem hintName : asciiBytes "hint".toList = [0x68, 0x69, 0x6E, 0x74] := by decide

theorem formParse_renderHints {hints : List Hint} (nonempty : hints ≠ []) :
    formParse (asciiBytes (renderHints hints)) =
      hints.map (fun hint => (asciiBytes "hint".toList, asciiBytes hint.val)) := by
  unfold formParse
  rw [splitAll_renderHints nonempty]
  rw [List.filter_eq_self.mpr (by
    intro piece hp
    obtain ⟨h, -, rfl⟩ := List.mem_map.mp hp
    rw [hintPiece, hintName]
    rfl)]
  rw [List.map_map]
  exact List.map_congr_left (fun hint _ => formTuple_hint hint)

theorem hintValues_rendered (hints : List Hint) :
    hintValues (renderedQuery hints) = hints.map (fun hint => asciiBytes hint.val) := by
  cases hints with
  | nil => rfl
  | cons hint rest =>
    simp only [hintValues, renderedQuery, Option.getD_some]
    rw [formParse_renderHints (by simp), List.filter_eq_self.mpr (by
      intro tuple ht
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp ht
      simp), List.map_map]
    rfl

theorem collectHints_rendered :
    ∀ hints : List Hint, collectHints (hints.map (fun hint => asciiBytes hint.val)) = .ok hints
  | [] => rfl
  | hint :: rest => by
    have small : (asciiBytes hint.val).all (· < 0x80) = true := by
      simpa [List.all_eq_true] using fun x hx => (hintBytes hint x hx).2.2.2.2
    have chars := asciiChars_asciiBytes hint
    simp only [List.map_cons, collectHints, small, ite_true]
    split
    · rw [collectHints_rendered rest]
      simp only [Outcome.map, Outcome.ok.injEq, List.cons.injEq, and_true]
      exact Subtype.ext chars
    · rename_i bad; rw [chars, hint.property] at bad; cases bad
    · rename_i bad; rw [chars, hint.property] at bad; cases bad

/-- The characters after the `/` that follows the CID. -/
def renderedTail (hints : List Hint) : List Char :=
  match hints with
  | [] => []
  | hints => '?' :: renderHints hints

theorem renderChars_eq (url : RaslUrl) :
    url.renderChars = "rasl://".toList ++ (cidText url.cid ++ ('/' :: renderedTail url.hints)) := by
  simp only [RaslUrl.renderChars, List.append_assoc, List.cons_append, List.nil_append]
  rfl

/-- A property of every character of a rendered query. -/
theorem forall_renderHints_of {P : Char → Prop} [DecidablePred P]
    (h : ∀ n : Fin 128, Host.isHintChar (Char.ofNat n.val) = true → P (Char.ofNat n.val))
    (literal : ∀ c ∈ "hint=".toList, P c) (amp : P '&') {hints : List Hint} :
    ∀ c ∈ renderHints hints, P c :=
  forall_renderHints literal amp (fun _ hc =>
    ascii_forall (P := fun c => Host.isHintChar c = true → P c) h (isHintChar_toNat hc) hc)

theorem preprocess_render (url : RaslUrl) : preprocess url.renderChars = url.renderChars := by
  apply preprocess_of_forall
  rw [renderChars_eq]
  intro c hc
  simp only [List.mem_append, List.mem_cons] at hc
  rcases hc with hc | hc | rfl | hc
  · rw [rasl_toList] at hc; revert hc; revert c; decide
  · exact (cidFacts url.cid c hc).1
  · decide
  · unfold renderedTail at hc
    split at hc
    · simp at hc
    · simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact forall_renderHints_of (P := fun c => isC0ControlOrSpace c = false) (by decide)
          (by decide) (by decide) c hc

theorem parseNonSpecial_render (scheme : List Char) (url : RaslUrl) :
    parseNonSpecial scheme ('/' :: '/' :: (cidText url.cid ++ ('/' :: renderedTail url.hints))) =
      .ok ⟨scheme, some ⟨none, cidText url.cid, none⟩, ['/'], renderedQuery url.hints, none⟩ := by
  have facts := cidFacts url.cid
  have noHash : ∀ c ∈ '/' :: '/' :: (cidText url.cid ++ ('/' :: renderedTail url.hints)), c ≠ '#' := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | rfl | hc
    · decide
    · decide
    · exact (facts c hc).2.1
    · decide
    · unfold renderedTail at hc
      split at hc
      · simp at hc
      · simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · decide
        · exact forall_renderHints_of (P := fun c => c ≠ '#') (by decide) (by decide) (by decide) c hc
  have noQuestion : ∀ c ∈ '/' :: '/' :: (cidText url.cid ++ ['/']), c ≠ '?' := by
    intro c hc
    simp only [List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | rfl | hc | rfl | hc
    · decide
    · decide
    · exact (facts c hc).2.2.1
    · decide
    · simp at hc
  have path : splitFirst '/' (cidText url.cid ++ ['/']) = (cidText url.cid, some []) :=
    splitFirst_append_cons (fun c hc => (facts c hc).2.2.2.1)
  unfold parseNonSpecial
  rw [splitFirst_of_not_mem noHash]
  cases hints : url.hints with
  | nil =>
    simp only [renderedTail, renderedQuery]
    rw [splitFirst_of_not_mem noQuestion]
    simp only [Option.map_none]
    rw [path, parseAuthority_cid]
  | cons hint rest =>
    simp only [renderedTail, renderedQuery]
    rw [show '/' :: '/' :: (cidText url.cid ++ '/' :: '?' :: renderHints (hint :: rest)) =
      ('/' :: '/' :: (cidText url.cid ++ ['/'])) ++ '?' :: renderHints (hint :: rest) by simp]
    rw [splitFirst_append_cons noQuestion]
    simp only [Option.map_some]
    rw [path, parseAuthority_cid]
    simp only [queryEncode]
    rw [percentEncode_of_forall (forall_renderHints_of (P := fun c => inQuerySet c = false)
      (by decide) (by decide) (by decide))]

/-- **Round trip.** The parse of a rendered RASL URL. -/
theorem parse_render (url : RaslUrl) :
    Formats.Rasl.parse url.render = .ok ⟨⟨"rasl".toList, some ⟨none, cidText url.cid, none⟩, ['/'],
      renderedQuery url.hints, none⟩, url.cid, url.hints⟩ := by
  unfold Formats.Rasl.parse RaslUrl.render
  rw [String.toList_ofList, preprocess_render, renderChars_eq, splitScheme_rasl]
  dsimp only
  simp only [show registeredSchemes.contains "rasl".toList = true by decide, ↓reduceIte]
  rw [parseNonSpecial_render]
  simp only [interpret, interpretRecord, String.ofList_toList, Cid.read_render,
    hintValues_rendered, collectHints_rendered, Outcome.map]

end Silmaril.Proofs.Formats.Rasl
