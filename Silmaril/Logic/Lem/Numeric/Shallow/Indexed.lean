module

public import Silmaril.Logic.Lem.Numeric.Shallow.Standard
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Thms

/-! # Sized constructors with member-specific parameter profiles -/

public section
namespace Silmaril.Logic.Lem
open Elaboration (World Extension components)
open Standard.Variant.Indexed (Exported)
variable {w v : World} {g : Datatype.Indexed.Schema} {i : g.header.Index} {c : g.group.Tag i}
  {x : String} (E : Exported w g) (name : (g.group.body i).constructorName c = some x)
  (sized : (g.heads i).numArity ≠ 0)

/-- The native function used in the transport laws applies the actual
constructor tag to the ordered fields of the selected member. -/
theorem Numeric.indexed_injection (ν : Numeric.Assignment (g.heads i).numArity)
    (ok : Numeric.Satisfies (g.labels.ctorScheme i c).ranges ν) (δ : Core.TyEnv (g.heads i).arity) :
    letI := w.types
    HEq ((g.labels.ctorFamily i c).denote E.layout.model ν ok δ)
      (Core.Curried.curry δ _ _ (E.layout.make i (ν, δ) c)) := by
  let _ := w.types
  exact ((g.labels.ctorFamily i c).denote_at E.layout.model ν ok δ).trans
    (g.labels.ctorFamily_eval i c ν E.layout δ ok)

include name sized in
/-- Keep the canonical symbol and the *original* member model through
arbitrary later installations. No common arity for the group is needed. -/
theorem Numeric.indexed_after (e : Extension w v) :
    letI := w.types
    ∃ f : Pattern.Includes (v.runtimeAt e.types_eq) E.layout.model,
      v.familyAt (g.header.modulePath ++ [x]) = some ((g.labels.ctorFamily i c).map f.hom) := by
  obtain ⟨f, found, _⟩ := E.atFamily name sized
  exact ⟨e.includes rfl f, e.family found⟩

include name sized in
/-- A typed import supplies the member's two ordered lists, even when
a size in the result head is absent from every field. -/
theorem Numeric.Adapter.Imported.eval_indexed {ns path sizes args a}
    (u : Imported v ns path sizes args a) (e : Extension w v)
    (key : ns.Resolves (components path) (g.header.modulePath ++ [x])) :
    letI := w.types
    ∃ (hs : (g.heads i).numArity = sizes.length) (ht : (g.heads i).arity = args.length),
      let ν := fun j => sizes.get (Fin.cast hs j)
      let τ := fun j => args.get (Fin.cast ht j)
      let δ := fun j => (τ j).denote Fin.elim0
      a = (g.labels.ctorTy i c ν).subst τ ∧ HEq (u.term.value (v.runtimeAt e.types_eq) Fin.elim0)
        (Core.Curried.curry δ _ _ (E.layout.make i (ν, δ) c)) := by
  let _ := w.types
  obtain ⟨f, found⟩ := Numeric.indexed_after E name sized e
  obtain ⟨hs, ht, ok, ty, value⟩ := u.atKey e.types_eq key found
  exact ⟨hs, ht, (by rw [← g.labels.erase_ctorScheme]; exact ty), value.trans
    ((heq_of_eq ((g.labels.ctorFamily i c).eval_map _ _ _ f.agrees _ ok _)).trans
      (g.labels.ctorFamily_eval i c _ E.layout _ ok))⟩

variable {t reg a fs path} {b : Elaboration.Build t reg a fs}

include name sized in
/-- Equality as dependent functions over *all* sizes and carriers.
This also rewrites the denotation of any admitted symbolic pullback. -/
theorem Shallow.FamilyValue.indexed (u : FamilyValue b path (g.labels.ctorFamily i c).profile)
    (e : Extension w b.world) (key : u.key = g.header.modulePath ++ [x]) :
    letI := w.types
    u.atModel e.types_eq = (g.labels.ctorFamily i c).denote E.layout.model := by
  let _ := w.types
  obtain ⟨f, found⟩ := Numeric.indexed_after E name sized e
  exact u.ofIncludes e.types_eq f (key.symm ▸ found)

end Silmaril.Logic.Lem
