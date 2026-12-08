module
public import Silmaril.Formats.Transport.Utf8.Thms

/-!
# Checked examples of transport along codecs

1. Strict UTF-8: a text PER (equal length) pulled back to bytes, with an
   ill-formed input outside its domain.
2. A non-canonical codec: direct pullback and image differ.
3. A nondeterministic format whose reindexed PER is strictly smaller than the
   direct pullback of its PER, because the chain that joins two values passes
   through a carrier value outside the decoder's image.
-/
@[expose] public section
namespace Silmaril.Formats.Transport.Examples

/-! ## 1. Strict UTF-8 -/

/-- Texts of equal length (in characters). -/
def sameLength : PER String := PER.kernel String.length

example : (utf8.pullPER sameLength).rel ⟨"ab".toUTF8⟩ ⟨"é!".toUTF8⟩ :=
  (utf8_pullPER_rel sameLength "ab" "é!").mpr rfl

example : ¬ (utf8.pullPER sameLength).rel ⟨"ab".toUTF8⟩ ⟨"abc".toUTF8⟩ := by
  rw [utf8_pullPER_rel]
  intro h
  change "ab".length = "abc".length at h
  have h₂ : "ab".length = 2 := rfl
  have h₃ : "abc".length = 3 := rfl
  omega

/-- A lone continuation byte is not UTF-8. -/
def stray : Bytes := Bytes.ofList [0x80]

theorem stray_not_utf8 : ¬ stray.IsUtf8 := by
  rw [Bytes.IsUtf8, stray, Bytes.toList_ofList, ← Utf8.isWellFormed_iff]
  decide

example : ¬ (utf8.pullPER sameLength).Dom stray := utf8_pullPER_not_dom _ stray_not_utf8

example : utf8.decode stray = none := by
  cases h : utf8.decode stray with
  | none => rfl
  | some text => exact absurd ((utf8_dom_iff stray).mp ⟨text, h⟩) stray_not_utf8

/-! ## 2. A lenient (non-canonical) parity codec -/

/-- Reads any natural number as its parity; writes `0` or `1`. -/
def parity : Codec Nat Bool :=
  Codec.ofTotal (fun n => some (n % 2 == 1)) (fun b => if b then 1 else 0)
    (fun b => by cases b <;> rfl)

/-- `0` and `2` decode to the same value… -/
example : (parity.pullPER (PER.equality Bool)).rel 0 2 :=
  ⟨false, false, rfl, rfl, rfl⟩

/-- …but `2` is not an encoding, so the image does not relate them. -/
example : ¬ (parity.pushPER (PER.equality Bool)).rel 0 2 := by
  rintro ⟨a, b, _, hb, _⟩
  cases b <;> simp [parity, Codec.ofTotal] at hb

example : ¬ parity.CanonicalOn (PER.equality Bool).Dom := by
  intro h
  have := h (s := 2) (a := false) rfl rfl
  simp [parity, Codec.ofTotal] at this

/-! ## 3. Generated versus direct PERs -/

/-- `0 ↦ false`, `1 ↦ false, true`, `2 ↦ true`: ambiguous at `1`. -/
def ambiguous : EncRel (Fin 3) Bool := fun t b =>
  (t = 0 ∧ b = false) ∨ t = 1 ∨ (t = 2 ∧ b = true)

/-- Decodes `0` and `2` but never produces `1`. -/
def skipOne : Codec Bool (Fin 3) where
  decode b := some (if b then 2 else 0)
  encode t := if t = 0 then some false else if t = 2 then some true else none
  decode_encode := by decide

/-- The direct pullback relates `false` and `true`, through `0 ~ 1 ~ 2`. -/
theorem direct_rel : (skipOne.pullPER (PER.ofRelation ambiguous)).rel false true := by
  refine ⟨0, 2, rfl, rfl, ?_⟩
  exact .tail (.single ⟨false, .inl ⟨rfl, rfl⟩, .inr (.inl rfl)⟩)
    ⟨true, .inr (.inl rfl), .inr (.inr ⟨rfl, rfl⟩)⟩

theorem reindexed_functional : (skipOne.pullRel ambiguous).Functional := by
  rintro s a a' ⟨t, ht, h⟩ ⟨t', ht', h'⟩
  cases s <;> simp [skipOne] at ht ht' <;> subst ht ht' <;>
    simp [ambiguous] at h h' <;> rw [h, h']

/-- The PER generated after reindexing does not relate them. -/
theorem not_generated_rel : ¬ (PER.ofRelation (skipOne.pullRel ambiguous)).rel false true := by
  change ¬ (skipOne.pullRel ambiguous).per false true
  rw [reindexed_functional.per_eq_same]
  rintro ⟨a, ⟨t, ht, h⟩, ⟨t', ht', h'⟩⟩
  simp [skipOne] at ht ht'
  subst ht ht'
  simp [ambiguous] at h h'
  rw [h] at h'; cases h'

/-- So the comparison is strict, and `1` (not in the image) is why. -/
example : PER.ofRelation (skipOne.pullRel ambiguous) ≠
    skipOne.pullPER (PER.ofRelation ambiguous) := fun h =>
  not_generated_rel (h ▸ direct_rel)

example : ¬ skipOne.EncodesOn ambiguous.Encodable := by
  intro h
  obtain ⟨s, hs⟩ := h (a := 1) ⟨true, .inr (.inl rfl)⟩
  simp [skipOne] at hs

/-! ## 4. Fullness needs supported formats -/

/-- `ambiguous` without its spellings at `1`. -/
def unambiguous : EncRel (Fin 3) Bool := fun t b => (t = 0 ∧ b = false) ∨ (t = 2 ∧ b = true)

/-- After reindexing along `skipOne`, the identity is a map from `ambiguous` to
`unambiguous`… -/
def reindexedId : skipOne.pullFormat.obj ⟨Bool, ambiguous⟩ ⟶ skipOne.pullFormat.obj ⟨Bool, unambiguous⟩ :=
  ⟨id, by
    rintro s a ⟨t, ht, k⟩
    refine ⟨t, ht, ?_⟩
    cases s <;> simp [skipOne] at ht <;> subst ht <;> simpa [ambiguous, unambiguous] using k⟩

/-- …but it is not the image of any map of the original formats, because
`ambiguous` has spellings (at `1`) outside the decoder's image. -/
example : ¬ ∃ f : (⟨Bool, ambiguous⟩ : EncCat (Fin 3)) ⟶ ⟨Bool, unambiguous⟩,
    skipOne.pullFormat.map f = reindexedId := by
  rintro ⟨f, hf⟩
  have hfn : f.fn = id := congrArg (fun h : skipOne.pullFormat.obj _ ⟶ skipOne.pullFormat.obj _ => h.fn) hf
  have := f.preserves 1 true (.inr (.inl rfl))
  rw [hfn] at this
  simp [unambiguous] at this

example : ¬ supportedBy skipOne.decode ⟨Bool, ambiguous⟩ := by
  intro h
  obtain ⟨s, hs⟩ := h 1 true (.inr (.inl rfl))
  cases s <;> simp [skipOne] at hs

end Silmaril.Formats.Transport.Examples
