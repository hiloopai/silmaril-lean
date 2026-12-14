module

public import Silmaril.Calculi.Forth.TypedInstitution.Interpretation.Defs
public import Silmaril.Calculi.Forth.Premonoidal.Kleisli.Framing

/-! Interpreting parallel Forth arrows in a distributive premonoidal category. -/

@[expose] public section
namespace Silmaril.Calculi.Forth.TypedInstitution

open CategoryTheory CategoryTheory.Limits Typed

variable {T : Type} {X : Signature T} {k : Fragment} {i o : Shape T}

/-- Append the same stack suffix to both endpoints without changing the code. -/
def Arrow.frame (a : Arrow k X i o) (s : Shape T) : Arrow k X (i ++ s) (o ++ s) :=
  ⟨a.code, a.typed.map (·.frame s), fun h => (a.expands h).map (·.frame s)⟩

def frame (k : Fragment) (X : Signature T) (s : Shape T) : Programs k X ⥤ Programs k X where
  obj p := ⟨p.shape ++ s⟩
  map a := Arrow.frame a s

instance (s : Shape T) : (frame k X s).Faithful :=
  ⟨fun h => Arrow.ext (congrArg (fun a : Arrow k X (_ ++ s) (_ ++ s) => a.code) h)⟩

theorem frame_natural {Y : Signature T} (f : X ⟶ Y) (s : Shape T) :
    frame k X s ⋙ rename k f = rename k f ⋙ frame k Y s := rfl

namespace Categorical

variable {C : Type*} [Category* C] [PremonoidalCategory C]
  [HasBinaryCoproducts C] [DistributiveTensor C] {L : Premonoidal.Layout T C}
  (M : Premonoidal.Model X.spec L)

/-- Coherence means that the interpretation depends only on the retained code and endpoints. -/
def Independent : Prop :=
  ∀ {ws i o} (p q : Finite X.spec X.bodies ws i o), M.denote p = M.denote q

noncomputable def interpretation (h : Independent M) : Interpretation X C where
  obj := L.obj
  alg := M.algebra
  skip _ := rfl
  seq _ _ := rfl
  coherent := h

theorem realizes (h : Independent M) (a : Arrow .finite X i o)
    (p : Finite X.spec X.bodies a.code i o) :
    (interpretation M h).semantics.map a.hom = M.denote p :=
  (interpretation M h).eval_eq_fold a p

end Categorical
end Silmaril.Calculi.Forth.TypedInstitution
