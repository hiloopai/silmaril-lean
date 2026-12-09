module

public import Silmaril.Semantics.SQLite.Relational.Observation.Defs
public import Silmaril.Semantics.Relational.Query.Thms
public import Mathlib.CategoryTheory.Category.Preorder

@[expose] public section

namespace Silmaril.SQLite.Relational.Ext

open CategoryTheory
open Silmaril.Relational (QueryRel)

variable {F Q R F' Q' F'' Q'' : Type*} {s t : Ext F Q R}
variable {a b : F} {q : Q} {family narrow : Q → Prop}

theorem le_iff_refines : s ≤ t ↔ QueryRel.Refines s t :=
  ⟨fun h {f q r} => h f q r, fun h f q r => @h f q r⟩

theorem meet_apply (f : F) (q : Q) (r : R) : (s ⊓ t) f q r ↔ s f q r ∧ t f q r := Iff.rfl
theorem join_apply (f : F) (q : Q) (r : R) : (s ⊔ t) f q r ↔ s f q r ∨ t f q r := Iff.rfl
theorem bot_apply (f : F) (q : Q) (r : R) : ¬ (⊥ : Ext F Q R) f q r := id
theorem top_apply (f : F) (q : Q) (r : R) : (⊤ : Ext F Q R) f q r := trivial

/-- The preorder category is thin. Arrows go from implementation to specification. -/
theorem nonempty_hom_iff : Nonempty (s ⟶ t) ↔ QueryRel.Refines s t :=
  ⟨fun ⟨f⟩ => le_iff_refines.mp f.le, fun h => ⟨homOfLE (le_iff_refines.mpr h)⟩⟩

theorem reindex_mono (file : F' → F) (query : Q' → Q) :
    Monotone (reindex (R := R) file query) :=
  fun _ _ h f q => h (file f) (query q)

/-- Covariant on inclusion arrows, contravariant in the index maps. -/
def reindexFunctor (file : F' → F) (query : Q' → Q) : Ext F Q R ⥤ Ext F' Q' R :=
  (reindex_mono file query).functor

@[simp] theorem reindex_id (s : Ext F Q R) : reindex id id s = s := rfl

theorem reindex_comp (file : F' → F) (query : Q' → Q) (g : F'' → F') (k : Q'' → Q') :
    reindex g k (reindex file query s) = reindex (file ∘ g) (query ∘ k) s := rfl

@[simp] theorem reindexFunctor_id :
    reindexFunctor id id = 𝟭 (Ext F Q R) := rfl

theorem reindexFunctor_comp (file : F' → F) (query : Q' → Q) (g : F'' → F') (k : Q'' → Q') :
    reindexFunctor (R := R) (file ∘ g) (query ∘ k) =
      reindexFunctor file query ⋙ reindexFunctor g k := rfl

theorem reindex_restrict (query : Q' → Q) :
    reindex id query s = QueryRel.restrict query s := rfl

theorem parse_parsed (parse : F' → Option F) (raw : Admitted parse) :
    parse raw.val = some (parsed parse raw) :=
  (Option.some_get raw.property).symm

theorem fileEquiv_equivalence (s : Ext F Q R) (family : Q → Prop) :
    Equivalence (s.FileEquiv family) :=
  ⟨fun _ _ _ _ => Iff.rfl, fun h q hq r => (h q hq r).symm,
    fun h k q hq r => (h q hq r).trans (k q hq r)⟩

/-- Observational equality is equality of extensions on the query subtype. -/
theorem fileEquiv_iff :
    s.FileEquiv family a b ↔
      reindex id (@Subtype.val Q family) s a = reindex id (@Subtype.val Q family) s b :=
  ⟨fun h => funext fun q => funext fun r => propext (h q.val q.property r),
    fun h q hq r => Iff.of_eq (congrFun (congrFun h ⟨q, hq⟩) r)⟩

theorem distinguishable_iff : s.Distinguishable family a b ↔ ¬ s.FileEquiv family a b := by
  simp only [Distinguishable, FileEquiv, not_forall, exists_prop]

theorem FileEquiv.mono (h : s.FileEquiv family a b) (sub : ∀ q, narrow q → family q) :
    s.FileEquiv narrow a b := fun q hq => h q (sub q hq)

theorem Distinguishable.mono (h : s.Distinguishable narrow a b)
    (sub : ∀ q, narrow q → family q) : s.Distinguishable family a b :=
  let ⟨q, hq, diff⟩ := h
  ⟨q, sub q hq, diff⟩

theorem FileEquiv.reindex {file : F' → F} {query : Q' → Q} {a b : F'} {small : Q' → Prop}
    (h : s.FileEquiv family (file a) (file b)) (sub : ∀ q, small q → family (query q)) :
    (s.reindex file query).FileEquiv small a b := fun q hq => h _ (sub q hq)

theorem atMostOne_reindex (file : F' → F) (query : Q' → Q) (f : F') (q : Q') :
    (reindex file query s).AtMostOne f q ↔ s.AtMostOne (file f) (query q) := Iff.rfl

theorem exactlyOne_reindex (file : F' → F) (query : Q' → Q) (f : F') (q : Q') :
    (reindex file query s).ExactlyOne f q ↔ s.ExactlyOne (file f) (query q) := Iff.rfl

theorem AtMostOne.of_le (h : t.AtMostOne a q) (le : s ≤ t) : s.AtMostOne a q :=
  fun {_ _} hx hy => h (le a q _ hx) (le a q _ hy)

theorem exactlyOne_iff : s.ExactlyOne a q ↔ (∃ r, s a q r) ∧ s.AtMostOne a q :=
  ⟨fun h => ⟨h.exists, fun {_ _} => h.unique⟩,
    fun ⟨⟨r, hr⟩, det⟩ => ⟨r, hr, fun _ seen => det seen hr⟩⟩

theorem deterministic_iff : QueryRel.Deterministic s ↔ ∀ f q, s.AtMostOne f q :=
  ⟨fun h f q => @h f q, fun h {f q} => @h f q⟩

theorem total_deterministic_iff :
    QueryRel.Total s ∧ QueryRel.Deterministic s ↔ ∀ f q, s.ExactlyOne f q :=
  ⟨fun ⟨total, det⟩ f q => (total f q).elim fun r hr => ⟨r, hr, fun _ seen => det seen hr⟩,
    fun h => ⟨fun f q => (h f q).exists, fun {f q} => (h f q).unique⟩⟩

theorem FileEquiv.atMostOne (h : s.FileEquiv family a b) (hq : family q) :
    s.AtMostOne a q ↔ s.AtMostOne b q := by
  simp only [AtMostOne, h q hq]

theorem FileEquiv.exactlyOne (h : s.FileEquiv family a b) (hq : family q) :
    s.ExactlyOne a q ↔ s.ExactlyOne b q := by
  simp only [ExactlyOne, h q hq]

end Silmaril.SQLite.Relational.Ext
