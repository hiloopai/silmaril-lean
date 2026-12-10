module

public import Silmaril.Logic.Lem.Standard.Thms

public section
namespace Silmaril.Logic.Lem.NameRestriction.Proofs
open Datatype.Source

variable {t : Surface.Target} {ss : Elaboration.Sources} {k : Elaboration.Key} {ds : List Surface.TypeDef}
theorem declared_sections {E F} (declared : DeclaresAll k E ds F) :
    ∀ d ∈ ds, SupportedSection d := by
  induction declared with
  | nil => simp
  | cons first rest ih =>
    simp only [List.forall_mem_cons]
    refine ⟨?_, ih⟩
    cases first <;> exact Fresh.sectionOK ‹_›

private theorem word_none {d : Surface.TypeDef} {P : Library.Word.Profile}
    (h : d.nameSection ≠ none) : Library.Word.opaque? P d = none := by
  unfold Library.Word.opaque?
  split <;> simp_all

theorem sections (a : Standard.Linked t ss) (src : Elaboration.InSources a.source.inputs k (.types ds))
    (d : Surface.TypeDef) (hd : d ∈ ds) : SupportedSection d := by
  by_cases hn : d.nameSection = none
  · simp [SupportedSection, hn]
  have localType : ∀ x c, ds = [x] → ¬ Library.Scalar.Declares k x c := by
    intro x c he h
    have hx : d = x := by simpa [he] using hd
    subst x
    cases h; exact hn rfl
  have localWord : k = ["Machine_word"] → ∀ x, ds = [x] →
      Library.Word.opaque? (Standard.wordProfile a.prepared.size) x = none := by
    intro _ x he
    have hx : d = x := by simpa [he] using hd
    subst x; exact word_none hn
  obtain ⟨s, _, alloc, _⟩ := a.datatypes src localType localWord
  exact declared_sections alloc.batch.declared d hd

end Silmaril.Logic.Lem.NameRestriction.Proofs
