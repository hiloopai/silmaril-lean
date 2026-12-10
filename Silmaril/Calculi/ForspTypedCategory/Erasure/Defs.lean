module

public import Silmaril.Calculi.ForspTypedCategory.Realization.Thms
public import Silmaril.Calculi.ForspCategory.Category.Thms

/-! # Erasure from typed programs to the balanced untyped category -/

@[expose] public section
namespace Silmaril.Calculi.ForspTypedCategory

open CategoryTheory ForspTyped Forsp.Reference

variable {A B : Interface}

def eraseProgram (f : A ⟶ B) : ForspCategory.Program rules.quote Int64 Prim :=
  ⟨f.words, balanced f⟩

theorem eraseProgram_body (f : A ⟶ B) : (eraseProgram f).body = f.erase :=
  (body_eq f).symm

/-- Erase interfaces to the single untyped store object, and programs
to their actual instructions. Every typed prefix is balanced. -/
def erasure : Interface ⥤ ForspCategory.Programs rules.quote Int64 Prim where
  obj _ := .store
  map := eraseProgram
  map_id _ := rfl
  map_comp f g := Subtype.ext (comp_words f g)

/-- Full reference semantics, including faults on unrelated inputs. -/
def concrete : Interface ⥤ RelCat :=
  erasure ⋙ ForspCategory.semantics rules (Forsp.graph handler)

/-- Project a realization to a live untyped state. -/
def storeGraph (A : Interface) : RelCat.graphFunctor.obj (Realization A) ⟶ concrete.obj A :=
  .ofRel {p | p.2 = .ok p.1.store}

/-- Observe the result stack from any representative of a semantic input. -/
def stackView (A B : Interface) : ForspCategory.View String Int64 Prim World A.Space B.stack.Meaning where
  input := Related A.ctx A.stack
  output _ _ r y := ∃ out, r = .ok out ∧ B.stack.Rel y out.stack

end Silmaril.Calculi.ForspTypedCategory
