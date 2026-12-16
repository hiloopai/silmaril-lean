module

public import Silmaril.SSA.FreydInstitution.Models

public section
namespace Silmaril.Proofs.SSA.FreydInstitution

open CategoryTheory Opposite _root_.SSA Silmaril.SSA.CalculusInstitution
open Silmaril.SSA.FreydInstitution

universe w v u i
variable {H : Type i} {b : H → World.{w,v,u}} (B : Models b) {S : Sig}

theorem sat_view {L : Language.{1,0,0} Sig} (F : Freyd.Fragment.{w,v,u,w} L)
    (p : Sentence L S) (M : B.categories.obj (op S)) :
    ((B.sem F).room S).Sat M p ↔ ((F.inFamily b).room S).Sat ⟨B.view M⟩ p := by
  let check (a : (h : H) × Interp p.source (b h).K) :=
    F.eval (b a.1) a.2 p.equation.lhs = F.eval (b a.1) a.2 p.equation.rhs
  exact iff_of_eq (congrArg check (B.reduct p.link M))

theorem direct_inline (S : Sig) (p : Sentence directQ S) (M : B.categories.obj (op S)) :
    ((B.sem directSem).room S).Sat M p ↔ (B.sem directSem).Holds M (directAction.inline p) := by
  rw [sat_view]
  rcases p with ⟨A, f, e⟩
  obtain ⟨a, rfl⟩ := direct_onto e
  exact Freyd.sat_inlineIter b ⟨A,f,a⟩ ⟨B.view M⟩

theorem label_inline (S : Sig) (p : Sentence labelQ S) (M : B.categories.obj (op S)) :
    ((B.sem labelSem).room S).Sat M p ↔ (B.sem labelSem).Holds M (labelAction.inline p) := by
  rw [sat_view]
  rcases p with ⟨A, f, e⟩
  obtain ⟨a, rfl⟩ := label_onto e
  exact Freyd.sat_inlineLab b ⟨A,f,a⟩ ⟨B.view M⟩

theorem encoded_inline (S : Sig) (p : Sentence encoded S) (M : B.categories.obj (op S)) :
    ((B.sem encodedSem).room S).Sat M p ↔ (B.sem encodedSem).Holds M (encodedAction.inline p) := by
  change _ ↔ (B.sem directSem).Holds M (forget (encodedMap p.link p.equation))
  rw [forget_natural]
  exact direct_inline B S ⟨p.source,p.link,forget p.equation⟩ M

end Silmaril.Proofs.SSA.FreydInstitution
