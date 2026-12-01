module

public import Silmaril.Formats.Tokenization.Literal.Defs
import Silmaril.Proofs.Formats.Tokenization.Literal.Basic

public section

namespace Silmaril.Proofs.Formats.Tokenization.Literal

open Silmaril.Formats.Tokenization.Literal
open Silmaril.Formats.Tokenization (Bytes)

universe u v

variable {κ : Type u} {τ : Type v}

theorem wordSet_antisymm {s t : WordSet κ}
    (hst : s.Included t) (hts : t.Included s) : s = t := by
  funext k
  exact propext ⟨hst k, hts k⟩

theorem lookup_antisymm {f g : Lookup κ τ}
    (hfg : f.Included g) (hgf : g.Included f) : f = g := by
  funext k
  cases hf : f k with
  | some v => exact (hfg k v hf).symm
  | none =>
    cases hg : g k with
    | none => rfl
    | some v => simpa only [hf] using (hgf k v hg)

theorem domain_interAgree [DecidableEq τ] (f g : Lookup κ τ) (k : κ) :
    (f.interAgree g).domain k ↔ ∃ v, f k = some v ∧ g k = some v := by
  cases hf : f k <;> simp [Lookup.domain, Lookup.interAgree, hf]

theorem utf8Image_apply (s : StringSet) (bs : Bytes) :
    utf8Image s bs = (match String.fromUTF8? bs.toByteArray with
      | some w => s w
      | none => False) := by
  apply propext
  simp only [utf8Image, ← decode_utf8_iff]
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf8Image_union (s t : StringSet) :
    utf8Image (s.union t) = (utf8Image s).union (utf8Image t) := by
  funext bs
  simp only [WordSet.union, utf8Image_apply]
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf8Image_inter (s t : StringSet) :
    utf8Image (s.inter t) = (utf8Image s).inter (utf8Image t) := by
  funext bs
  simp only [WordSet.inter, utf8Image_apply]
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf8Image_diff (s t : StringSet) :
    utf8Image (s.diff t) = (utf8Image s).diff (utf8Image t) := by
  funext bs
  simp only [WordSet.diff, utf8Image_apply]
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf8Image_included_iff {s t : StringSet} :
    (utf8Image s).Included (utf8Image t) ↔ s.Included t := by
  constructor
  · intro h w hw
    have ⟨v, hv, he⟩ := h (utf8 w) ⟨w, hw, rfl⟩
    rwa [utf8_eq_iff.mp he] at hv
  · intro h _ ⟨w, hw, he⟩
    exact ⟨w, h w hw, he⟩

theorem utf8Lookup_some_iff {f : Lookup String τ} {bs : Bytes} {v : τ} :
    utf8Lookup f bs = some v ↔ ∃ w, f w = some v ∧ utf8 w = bs := by
  simp only [utf8Lookup, Option.bind_eq_some_iff, decode_utf8_iff, and_comm]

theorem utf8Lookup_included_iff {f g : Lookup String τ} :
    (utf8Lookup f).Included (utf8Lookup g) ↔ f.Included g := by
  constructor
  · intro h w v hw
    have ⟨w', hv, he⟩ := utf8Lookup_some_iff.mp (h (utf8 w) v
      (utf8Lookup_some_iff.mpr ⟨w, hw, rfl⟩))
    rwa [utf8_eq_iff.mp he] at hv
  · intro h bs v hv
    obtain ⟨w, hw, he⟩ := utf8Lookup_some_iff.mp hv
    exact utf8Lookup_some_iff.mpr ⟨w, h w v hw, he⟩

theorem domain_utf8Lookup (f : Lookup String τ) :
    (utf8Lookup f).domain = utf8Image f.domain := by
  funext bs
  simp only [Lookup.domain, utf8Lookup, utf8Image_apply]
  cases String.fromUTF8? bs.toByteArray <;> simp

theorem utf8Lookup_union (f g : Lookup String τ) :
    utf8Lookup (f.union g) = (utf8Lookup f).union (utf8Lookup g) := by
  funext bs
  simp only [utf8Lookup, Lookup.union]
  cases String.fromUTF8? bs.toByteArray <;> rfl

theorem utf8Lookup_interKeys (f g : Lookup String τ) :
    utf8Lookup (f.interKeys g) = (utf8Lookup f).interKeys (utf8Lookup g) := by
  funext bs
  simp only [utf8Lookup, Lookup.interKeys]
  cases String.fromUTF8? bs.toByteArray <;> rfl

theorem utf8Lookup_interAgree [DecidableEq τ] (f g : Lookup String τ) :
    utf8Lookup (f.interAgree g) = (utf8Lookup f).interAgree (utf8Lookup g) := by
  funext bs
  cases h : String.fromUTF8? bs.toByteArray <;> simp [utf8Lookup, Lookup.interAgree, h]

theorem utf8Lookup_diffKeys (f g : Lookup String τ) :
    utf8Lookup (f.diffKeys g) = (utf8Lookup f).diffKeys (utf8Lookup g) := by
  funext bs
  simp only [utf8Lookup, Lookup.diffKeys]
  cases String.fromUTF8? bs.toByteArray <;> rfl

theorem lookup_lower_erase (t : CharTrie τ) :
    (CharTrie.lower t.erase).lookup = t.lower.erase.lookup := by
  rw [lookup_lower, Sparse.lookup_erase, lookup_lower]
  funext bs
  unfold utf8Lookup
  cases h : String.fromUTF8? bs.toByteArray with
  | none => rfl
  | some s => exact congrFun (Sparse.lookup_erase t) s.toList

end Silmaril.Proofs.Formats.Tokenization.Literal

end
