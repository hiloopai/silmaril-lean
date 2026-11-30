module

public import Silmaril.Semantics.ModuleTranslation.Link.Thms

@[expose] public section

namespace Silmaril.Proofs.Semantics.ModuleTranslation.Link

open Silmaril.Semantics.ModuleTranslation.Link

def source : SetRel (Unit × Unit) Unit := Set.univ
def target : SetRel (Bool × Unit) Unit := {p | p.1.1 = true}
def left : SetRel Unit Bool := Set.univ

/-- Both projected inclusions hold because the left input can translate to true.
The particular translation to false leaves no target link. -/
theorem projected_equality_without_forth :
    source.comp SetRel.id = (paired left SetRel.id).comp target ∧
      ¬ Forth source target left SetRel.id SetRel.id := by
  constructor
  · ext ⟨a, y⟩
    constructor
    · intro _
      exact ⟨(true, a.2), ⟨trivial, rfl⟩, rfl⟩
    · intro _
      exact ⟨y, trivial, rfl⟩
  · intro forth
    obtain ⟨_, h, _⟩ := forth (a := ((), ())) (b := (false, ())) (x := ())
      trivial ⟨trivial, rfl⟩
    exact Bool.noConfusion (show false = true from h)

end Silmaril.Proofs.Semantics.ModuleTranslation.Link
