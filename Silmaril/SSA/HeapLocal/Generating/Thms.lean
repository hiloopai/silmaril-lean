module

public import Silmaril.SSA.HeapLocal.BiMaps.Thms

/-! # Generating families for local heap algebras -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {X Y Z W : Alg A H b} {U V : Family A H}

variable {U' V' : Family A H}

/-- A family of elements in the algebra, indexed in the heap slice. -/
abbrev Chart (U : Family A H) (X : Alg A H b) := Hom U X.A

abbrev full (X : Alg A H b) : Chart X.A X := Hom.id _

abbrev seeds (b : Bool) (U : Family A H) : Chart U (Free b U) := HeapLocal.unit b U

def image (u : Chart U X) (f : X ⟶ Y) : Chart U Y := u.comp (underlying f)

noncomputable def box (u : Chart U X) (v : Chart V Y) : Chart (tensor U V) (tensorAlg X Y) :=
  (tensorMap u v).comp (generators X Y)

/-- A generating family detects equality of homomorphisms into every algebra. -/
def Generates (u : Chart U X) : Prop := ∀ Z : Alg A H b, Function.Injective (image (Y := Z) u)

theorem full_generates (X : Alg A H b) : Generates (full X) := fun _ _ _ h => hom_ext h

theorem seeds_generate (b : Bool) (U : Family A H) : Generates (seeds b U) := by
  intro Z f g e
  exact (fold_unique f).symm.trans ((congrArg (fold (X := Z)) e).trans (fold_unique g))

theorem image_id (u : Chart U X) : image u (𝟙 X) = u := rfl

theorem image_comp (u : Chart U X) (f : X ⟶ Y) (g : Y ⟶ Z) :
    image u (f ≫ g) = image (image u f) g := rfl

theorem image_pre (k : Hom U' U) (u : Chart U X) (f : X ⟶ Y) :
    image (k.comp u) f = k.comp (image u f) := rfl

theorem box_pre_left (k : Hom U' U) (u : Chart U X) (v : Chart V Y) :
    box (X := X) (k.comp u) v = (tensorMap k (Hom.id V)).comp (box u v) := rfl

theorem box_pre_right (k : Hom V' V) (u : Chart U X) (v : Chart V Y) :
    box u (Y := Y) (k.comp v) = (tensorMap (Hom.id U) k).comp (box u v) := rfl

theorem image_both (u : Chart U X) (v : Chart V Y) (f : X ⟶ Z) (g : Y ⟶ W) :
    image (box u v) (both f g) = box (image u f) (image v g) :=
  congrArg (tensorMap u v).comp (both_fac f g)

theorem image_exchange (u : Chart U X) (v : Chart V Y) :
    image (box u v) (exchange X Y) = (swap U V).comp (box v u) :=
  congrArg (tensorMap u v).comp (exchange_fac X Y)

theorem image_closed (u : Chart U X) (f : tensorAlg X Y ⟶ Z) :
    image (box u (full Y)) f = applyHom Y Z (image u (closedEquiv X Y Z f)) := rfl

theorem box_generates_left {u : Chart U X} (h : Generates u) (Y : Alg A H b) :
    Generates (box u (full Y)) := by
  intro Z f g e
  rw [image_closed, image_closed] at e
  exact (closedEquiv X Y Z).injective (h _ (applyHom_injective Y Z e))

theorem image_swapped (u : Chart U X) (v : Chart V Y) (f : tensorAlg Y X ⟶ Z) :
    image (box u v) (exchange X Y ≫ f) = (swap U V).comp (image (box v u) f) := by
  rw [image_comp, image_exchange, image_pre]

theorem box_generates_right (X : Alg A H b) {v : Chart V Y} (h : Generates v) :
    Generates (box (full X) v) := by
  intro Z f g e
  apply (cancel_epi (braid Y X).hom).mp
  exact box_generates_left h X Z ((image_swapped v _ f).trans (by rw [e, ← image_swapped]; rfl))

/-- A free parameter admits any slice map linear in the computation variable. -/
noncomputable def paramDesc {k : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z k) :
    tensorAlg (Free b U) Y ⟶ Z :=
  (closedEquiv _ Y Z).symm (fold (X := homAlg Y Z) (curryLin Y Z h))

theorem param_fac {k : Hom (tensor U Y.A) Z.A} (h : LinearRight U Y Z k) :
    image (box (seeds b U) (full Y)) (paramDesc h) = k := by
  rw [image_closed, paramDesc, Equiv.apply_symm_apply]
  exact congrArg (applyHom Y Z) (unit_fold (X := homAlg Y Z) _)

theorem param_linear (u : Chart U X) (f : tensorAlg X Y ⟶ Z) :
    LinearRight U Y Z (image (box u (full Y)) f) :=
  applyHom_linear Y Z (image u (closedEquiv X Y Z f))

theorem box_linear (u : Chart U X) (Y : Alg A H b) :
    LinearRight U Y (tensorAlg X Y) (box u (full Y)) :=
  param_linear u (𝟙 _)

/-- Maps in a separating value context with one linear computation input. -/
noncomputable def paramEquiv (U : Family A H) (Y Z : Alg A H b) :
    (tensorAlg (Free b U) Y ⟶ Z) ≃ {k : Hom (tensor U Y.A) Z.A // LinearRight U Y Z k} where
  toFun f := ⟨image (box (seeds b U) (full Y)) f, param_linear (seeds b U) f⟩
  invFun k := paramDesc k.2
  left_inv f := box_generates_left (seeds_generate b U) Y Z (param_fac (param_linear (seeds b U) f))
  right_inv k := Subtype.ext (param_fac k.2)

end Silmaril.SSA.HeapLocal.Algebra
