module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Defs

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback

open Silmaril Silmaril.Wasm Silmaril.Wasm.Text.Core Silmaril.Wasm.Binaryen.Toolkit.Wat
open Silmaril.Formats.SExpEncoding Silmaril.Wasm.Wax.Full.PlainReadback

private theorem pass_iff (I : IdCtx) (fs : List SExp) (os : List FieldOut) :
    (Source.mapCertified (Source.field? I) fs).map Subtype.val = some os ↔ Pass I fs os := by
  unfold Pass
  induction fs generalizing os with
  | nil => cases os <;> simp [Source.mapCertified]
  | cons f fs ih =>
    cases hf : Source.field? I f with
    | none => cases os <;> simp [Source.mapCertified, hf]
    | some o =>
      cases hr : Source.mapCertified (Source.field? I) fs <;> rw [hr] at ih <;> cases os
      all_goals try rw [List.forall₂_cons, ← ih]
      all_goals simp [Source.mapCertified, hf, hr]

/-- Relate a certified bind to its value, so no proof terms need rewriting. -/
private theorem bind_iff {α β : Type} {p : α → Prop} {q : β → Prop}
    (a : Option (Subtype p)) (k : Subtype p → Option (Subtype q)) (b : β) :
    (a.bind k).map Subtype.val = some b ↔
      ∃ v, a.map Subtype.val = some v ∧ ∀ h : p v, (k ⟨v, h⟩).map Subtype.val = some b := by
  cases a with
  | none => simp
  | some v => simp [v.property]

theorem source_iff {x : SExp} {m : Wasm.Module} :
    (Source.module? x).map Subtype.val = some m ↔ Elaborates x m := by
  unfold Source.module?
  simp only [Option.bind_eq_bind, bind_iff, pass_iff]
  constructor
  · rintro ⟨fs, he, h⟩
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp he
    obtain ⟨first, hi, h⟩ := h v.property
    obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.mp ((pass_iff ..).mpr hi)
    subst first
    obtain ⟨final, hr, h⟩ := h a.property
    obtain ⟨b, _, hb⟩ := Option.map_eq_some_iff.mp ((pass_iff ..).mpr hr)
    subst final
    specialize h b.property
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ⟨_, _, _, ⟨he, hi, hr, by assumption, by assumption, by assumption, by assumption⟩,
      Option.some.inj h⟩
  · rintro ⟨fs, first, final, h, rfl⟩
    refine ⟨fs, h.envelope, fun _ => ⟨first, h.initial, fun _ => ⟨final, h.refined, fun _ => ?_⟩⟩⟩
    split
    · split
      · split
        · split
          · rfl
          · exact absurd h.starts ‹_›
        · exact absurd h.ordered ‹_›
      · exact absurd h.valid ‹_›
    · exact absurd h.fixed ‹_›

theorem supported {x : SExp} {m : Wasm.Module} (h : Elaborates x m) :
    parseSupported? x = some m := by
  have hs := source_iff.mpr h
  unfold parseSupported?
  split
  · obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.mp hs
    exact congrArg some (watSyntax_functional (parseCanonicalWith?_sound ‹_›) v.property)
  · exact hs

theorem supported_iff {x : SExp} {m : Wasm.Module} :
    parseSupported? x = some m ↔
      (parseModule? x .extended = some m ∧ moduleSyntax? m = some x) ∨ Elaborates x m := by
  constructor
  · intro h
    unfold parseSupported? at h
    split at h
    · rename_i v hv
      cases h
      refine Or.inl ⟨?_, parseCanonicalWith?_reifies hv⟩
      obtain ⟨a, ha, he⟩ := Option.bind_eq_some_iff.mp hv
      split at he <;> cases he
      exact ha
    · exact Or.inr (source_iff.mp h)
  · rintro (⟨hp, hx⟩ | h)
    · simp [parseSupported?, parseCanonicalWith?, hp, hx]
    · exact supported h

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback
