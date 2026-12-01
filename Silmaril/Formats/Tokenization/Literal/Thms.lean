module

public import Silmaril.Formats.Tokenization.Literal.Defs
import Silmaril.Proofs.Formats.Tokenization.Literal.Basic
import Silmaril.Proofs.Formats.Tokenization.Literal.Algebra

/-! # Literal dictionary laws

The trie equations are about complete keys. Prefix order is transported between
whole strings and their UTF-8 encodings. A byte traversal can also visit
intermediate nodes inside a multi-byte character.
-/

@[expose] public section

namespace Silmaril.Formats.Tokenization.Literal

universe u v

variable {κ : Type u} {τ : Type v}

namespace WordSet

theorem included_antisymm {s t : WordSet κ}
    (hst : s.Included t) (hts : t.Included s) : s = t :=
  Proofs.Formats.Tokenization.Literal.wordSet_antisymm hst hts

theorem union_least {s t u : WordSet κ} :
    (s.union t).Included u ↔ s.Included u ∧ t.Included u :=
  ⟨fun h => ⟨fun k hk => h k (.inl hk), fun k hk => h k (.inr hk)⟩,
   fun ⟨hs, ht⟩ k h => h.elim (hs k) (ht k)⟩

theorem inter_greatest {s t u : WordSet κ} :
    u.Included (s.inter t) ↔ u.Included s ∧ u.Included t :=
  ⟨fun h => ⟨fun k hk => (h k hk).1, fun k hk => (h k hk).2⟩,
   fun ⟨hs, ht⟩ k h => ⟨hs k h, ht k h⟩⟩

theorem diff_disjoint (s t : WordSet κ) (k : κ) : ¬ (s.diff t).inter t k :=
  fun ⟨⟨_, hn⟩, ht⟩ => hn ht

end WordSet

namespace Lookup

theorem included_antisymm {f g : Lookup κ τ}
    (hfg : f.Included g) (hgf : g.Included f) : f = g :=
  Proofs.Formats.Tokenization.Literal.lookup_antisymm hfg hgf

theorem domain_union (f g : Lookup κ τ) :
    (f.union g).domain = f.domain.union g.domain := by
  funext k
  cases hf : f k <;> cases hg : g k <;> simp [domain, union, WordSet.union, hf, hg]

theorem domain_interKeys (f g : Lookup κ τ) :
    (f.interKeys g).domain = f.domain.inter g.domain := by
  funext k
  cases hf : f k <;> cases hg : g k <;> simp [domain, interKeys, WordSet.inter, hf, hg]

theorem domain_diffKeys (f g : Lookup κ τ) :
    (f.diffKeys g).domain = f.domain.diff g.domain := by
  funext k
  cases hf : f k <;> cases hg : g k <;> simp [domain, diffKeys, WordSet.diff, hf, hg]

theorem domain_interAgree_iff [DecidableEq τ] (f g : Lookup κ τ) (k : κ) :
    (f.interAgree g).domain k ↔ ∃ v, f k = some v ∧ g k = some v :=
  Proofs.Formats.Tokenization.Literal.domain_interAgree f g k

end Lookup

namespace SparseTrie

variable {α : Type u} [BEq α]

theorem MapQuotient.ext {q r : MapQuotient α τ} (h : q.lookup = r.lookup) : q = r :=
  Quotient.inductionOn₂ q r (fun _ _ h => Quotient.sound h) h

theorem SetQuotient.ext {q r : SetQuotient α τ} (h : q.words = r.words) : q = r :=
  Quotient.inductionOn₂ q r (fun _ _ h => Quotient.sound h) h

variable [LawfulBEq α]

theorem lookup_insert (t : SparseTrie α τ) (key query : List α) (v : τ) :
    (t.insert key v).lookup query = if key == query then some v else t.lookup query :=
  Proofs.Formats.Tokenization.Literal.Sparse.lookup_insert t key query v

/-- Association-list lookup specifies the first-entry collision policy. -/
theorem lookup_ofEntries (es : List (List α × τ)) (key : List α) :
    (ofEntries es).lookup key = es.lookup key :=
  Proofs.Formats.Tokenization.Literal.Sparse.lookup_ofEntries es key

/-- A finite enumeration of exactly the key-payload pairs in the lookup graph. -/
theorem mem_entries (t : SparseTrie α τ) (key : List α) (v : τ) :
    (key, v) ∈ t.entries ↔ t.lookup key = some v :=
  Proofs.Formats.Tokenization.Literal.Sparse.mem_entries t key v

/-- Lookup determines the constructed trie on entry lists strictly ordered by
the same asymmetric key relation. This applies to the `ofEntries` images of
those lists. -/
theorem ofEntries_eq_of_ordered_lookup_eq {lt : List α → List α → Prop}
    (asymm : ∀ {a b}, lt a b → ¬ lt b a) {es fs : List (List α × τ)}
    (he : es.Pairwise fun a b => lt a.1 b.1) (hf : fs.Pairwise fun a b => lt a.1 b.1)
    (h : (ofEntries es).lookup = (ofEntries fs).lookup) :
    ofEntries es = ofEntries fs :=
  Proofs.Formats.Tokenization.Literal.Sparse.ofEntries_eq_of_ordered_lookup_eq
    (lt := lt) (es := es) (fs := fs) (fun hab => asymm hab) he hf h

theorem lookup_erase (t : SparseTrie α τ) :
    t.erase.lookup = fun key => (t.lookup key).map (fun _ => ()) :=
  Proofs.Formats.Tokenization.Literal.Sparse.lookup_erase t

theorem words_erase (t : SparseTrie α τ) : t.erase.words = t.words := by
  funext key
  simp [words, Lookup.domain, lookup_erase]

theorem lookup_union (t u : SparseTrie α τ) :
    (t.union u).lookup = t.lookup.union u.lookup :=
  Proofs.Formats.Tokenization.Literal.Sparse.lookup_union t u

theorem lookup_filter (t : SparseTrie α τ) (keep : List α → τ → Bool) :
    (t.filter keep).lookup = fun key => (t.lookup key).filter (keep key) :=
  Proofs.Formats.Tokenization.Literal.Sparse.lookup_filter t keep

theorem lookup_interKeys (t u : SparseTrie α τ) :
    (t.interKeys u).lookup = t.lookup.interKeys u.lookup :=
  lookup_filter t _

theorem lookup_interAgree [DecidableEq τ] (t u : SparseTrie α τ) :
    (t.interAgree u).lookup = t.lookup.interAgree u.lookup :=
  lookup_filter t _

theorem lookup_diffKeys (t u : SparseTrie α τ) :
    (t.diffKeys u).lookup = t.lookup.diffKeys u.lookup :=
  lookup_filter t _

theorem words_union (t u : SparseTrie α τ) :
    (t.union u).words = t.words.union u.words := by
  rw [words, lookup_union, Lookup.domain_union]
  rfl

theorem words_interKeys (t u : SparseTrie α τ) :
    (t.interKeys u).words = t.words.inter u.words := by
  rw [words, lookup_interKeys, Lookup.domain_interKeys]
  rfl

theorem words_diffKeys (t u : SparseTrie α τ) :
    (t.diffKeys u).words = t.words.diff u.words := by
  rw [words, lookup_diffKeys, Lookup.domain_diffKeys]
  rfl

end SparseTrie

namespace ByteTrie

theorem child_toFunctional (t : ByteTrie τ) (b : UInt8) :
    t.toFunctional.child? b = (t.child? b).map toFunctional :=
  Proofs.Formats.Tokenization.Literal.child_toFunctional t b

theorem lookup_toFunctional (t : ByteTrie τ) : t.toFunctional.lookup = t.lookup :=
  Proofs.Formats.Tokenization.Literal.lookup_toFunctional t

theorem words_toFunctional (t : ByteTrie τ) : t.toFunctional.words = t.words :=
  congrArg Lookup.domain (lookup_toFunctional t)

end ByteTrie

theorem decode_utf8_iff {bs : Bytes} {s : String} :
    String.fromUTF8? bs.toByteArray = some s ↔ utf8 s = bs :=
  Proofs.Formats.Tokenization.Literal.decode_utf8_iff

theorem utf8_eq_iff {s t : String} : utf8 s = utf8 t ↔ s = t :=
  Proofs.Formats.Tokenization.Literal.utf8_eq_iff

/-- Prefix order on complete UTF-8 endpoints, compared on Unicode characters. -/
theorem utf8_prefix_iff {s t : String} : utf8 s <+: utf8 t ↔ s.toList <+: t.toList :=
  Proofs.Formats.Tokenization.Literal.utf8_prefix_iff

theorem utf8Image_union (s t : StringSet) :
    utf8Image (s.union t) = (utf8Image s).union (utf8Image t) :=
  Proofs.Formats.Tokenization.Literal.utf8Image_union s t

theorem utf8Image_inter (s t : StringSet) :
    utf8Image (s.inter t) = (utf8Image s).inter (utf8Image t) :=
  Proofs.Formats.Tokenization.Literal.utf8Image_inter s t

theorem utf8Image_diff (s t : StringSet) :
    utf8Image (s.diff t) = (utf8Image s).diff (utf8Image t) :=
  Proofs.Formats.Tokenization.Literal.utf8Image_diff s t

theorem utf8Image_included_iff {s t : StringSet} :
    (utf8Image s).Included (utf8Image t) ↔ s.Included t :=
  Proofs.Formats.Tokenization.Literal.utf8Image_included_iff

theorem utf8Lookup_some_iff {f : Lookup String τ} {bs : Bytes} {v : τ} :
    utf8Lookup f bs = some v ↔ ∃ w, f w = some v ∧ utf8 w = bs :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_some_iff

theorem utf8Lookup_included_iff {f g : Lookup String τ} :
    (utf8Lookup f).Included (utf8Lookup g) ↔ f.Included g :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_included_iff

theorem domain_utf8Lookup (f : Lookup String τ) :
    (utf8Lookup f).domain = utf8Image f.domain :=
  Proofs.Formats.Tokenization.Literal.domain_utf8Lookup f

theorem utf8Lookup_union (f g : Lookup String τ) :
    utf8Lookup (f.union g) = (utf8Lookup f).union (utf8Lookup g) :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_union f g

theorem utf8Lookup_interKeys (f g : Lookup String τ) :
    utf8Lookup (f.interKeys g) = (utf8Lookup f).interKeys (utf8Lookup g) :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_interKeys f g

theorem utf8Lookup_interAgree [DecidableEq τ] (f g : Lookup String τ) :
    utf8Lookup (f.interAgree g) = (utf8Lookup f).interAgree (utf8Lookup g) :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_interAgree f g

theorem utf8Lookup_diffKeys (f g : Lookup String τ) :
    utf8Lookup (f.diffKeys g) = (utf8Lookup f).diffKeys (utf8Lookup g) :=
  Proofs.Formats.Tokenization.Literal.utf8Lookup_diffKeys f g

namespace CharTrie

theorem lookup_ofEntries (es : List (String × τ)) (s : String) :
    (ofEntries es).lookup s = es.lookup s :=
  Proofs.Formats.Tokenization.Literal.char_lookup_ofEntries es s

/-- Lowering gives precisely the transported lookup on every byte list. -/
theorem lookup_lower (t : CharTrie τ) : t.lower.lookup = utf8Lookup t.lookup :=
  Proofs.Formats.Tokenization.Literal.lookup_lower t

theorem lookup_lower_utf8 (t : CharTrie τ) (s : String) :
    t.lower.lookup (utf8 s) = t.lookup s := by
  rw [lookup_lower]
  simp [utf8Lookup, (decode_utf8_iff (s := s)).mpr rfl]

theorem words_lower (t : CharTrie τ) : t.lower.words = utf8Image t.words :=
  (congrArg Lookup.domain (lookup_lower t)).trans (domain_utf8Lookup t.lookup)

theorem lookup_lower_erase (t : CharTrie τ) :
    (lower t.erase).lookup = t.lower.erase.lookup :=
  Proofs.Formats.Tokenization.Literal.lookup_lower_erase t

end CharTrie

end Silmaril.Formats.Tokenization.Literal

end
