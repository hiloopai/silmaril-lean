module

public import Silmaril.SSA.FreydInstitution.Shape
public import Silmaril.SSA.CalculusInstitution.ModelTransport

/-! # Actual indexed Elgot Freyd interpretations of the three quotient languages -/

@[expose] public section
namespace Silmaril.SSA.FreydInstitution

open CategoryTheory Opposite _root_.SSA CalculusInstitution Silmaril.Logic.Institution

universe w v u i m n

/-- Interpret a class using any representative. Soundness of the source
equations establishes independence from the representative. -/
def directSem : Freyd.Fragment.{w,v,u,w} directQ where
  Den W _ I j := W.K.Hom (I.ctx j.1) (I.ty j.2)
  eval _ _ I _ := Quotient.lift I.interp (fun _ _ h => I.sound h)

def labelSem : Freyd.Fragment.{w,v,u,w} labelQ where
  Den _ _ I j := I.LSem (I.ctx j.1) (I.lty j.2.1) j.2.2
  eval _ _ I _ := Quotient.lift I.interpL (fun _ _ h => I.sound_lab h)

def encodedSem : Freyd.Fragment.{w,v,u,w} encoded where
  Den W _ I j := W.K.Hom (I.ctx (j.2.2.ext j.1)) (I.ty j.2.1.erase)
  eval _ _ I _ := Quotient.lift I.interp (fun _ _ h => I.sound h)

variable {H : Type i} (b : H → World.{w,v,u})

/-- The semantics needs the interpretation of each object, but the
institution retains the entire category, including its morphisms. -/
structure Models where
  categories : Sigᵒᵖ ⥤ Cat.{m,n}
  view : {S : Sig} → categories.obj (op S) → (h : H) × Interp S (b h).K
  reduct : ∀ {S T : Sig} (f : S ⟶ T) (M : categories.obj (op T)),
    view ((categories.map f.op).toFunctor.obj M) = ⟨(view M).1, Freyd.restrict f (view M).2⟩

def family : Models b :=
  ⟨Freyd.interpretations b ⋙ typeToCat, fun M => M.as, fun _ _ => rfl⟩

def isos {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]
    (K : H → IndexedElgotFreyd.{w} V) : Models (Freyd.world K) :=
  ⟨Freyd.groupoids K, fun M => ⟨M.bg, M.interp⟩, fun _ _ => rfl⟩

namespace Models

variable {b} (B : Models b) {S : Sig} {L : Language.{1,0,0} Sig}

def sem (F : Freyd.Fragment.{w,v,u,w} L) : Semantics L where
  models := B.categories
  Den M j := F.Den (b (B.view M).1) (B.view M).2 j
  eval M _ a := F.eval (b (B.view M).1) (B.view M).2 a

theorem holds_equations (M : B.categories.obj (op S)) (e : Equation labelQ S) :
    (B.sem encodedSem).Holds M (equations S e) ↔ (B.sem labelSem).Holds M e := by
  obtain ⟨a, rfl⟩ := label_onto e
  exact Freyd.holds_D b S ⟨B.view M⟩ a

theorem holds_forget (M : B.categories.obj (op S)) (e : Equation encoded S) :
    (B.sem directSem).Holds M (forget e) ↔ (B.sem encodedSem).Holds M e := Iff.rfl

end Models
end Silmaril.SSA.FreydInstitution
