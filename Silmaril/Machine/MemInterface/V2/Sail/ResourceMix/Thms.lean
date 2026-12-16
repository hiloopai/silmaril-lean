module

public import Silmaril.Machine.MemInterface.V2.Sail.ResourceMix.Defs
public import Silmaril.Machine.MemInterface.V2.Restrict.Thms

/-! # Coherence of the two restrictions and their command embeddings -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.ResourceMix

open CategoryTheory Control Visible
open Extension (sum inl forget)

variable {I A B : Interface.{0, 0}} {T E F G Q : Type}

theorem swap_swap : swap ⋙ swap = 𝟭 (Model I A B T E F G) := rfl

theorem forget_square :
    keepLeft ⋙ forget I A T E F = keepRight ⋙ forget I B T E G := rfl

theorem layer_forget :
    layer ⋙ forget (sum I A) B T (E ⊕ F) G = keepLeft ⋙ realize := rfl

instance : (keepLeft : Model I A B T E F G ⥤ _).Faithful where
  map_injective := by
    rintro X Y ⟨f, _, _⟩ ⟨g, _, _⟩ eq
    cases congrArg Extension.Extended.Hom.base eq
    rfl

instance : (keepRight : Model I A B T E F G ⥤ _).Faithful where
  map_injective := by
    rintro X Y ⟨f, _, _⟩ ⟨g, _, _⟩ eq
    cases congrArg Extension.Extended.Hom.base eq
    rfl

theorem command_square :
    (inl I A).comp (inl (sum I A) B) = (inl I B).comp (skip I A B) := rfl

theorem step_square :
    Extension.forgetStep (sum I A) B ⋙ Extension.forgetStep I A =
      StepCat.restrictFunctor (skip I A B) ⋙ Extension.forgetStep I B := rfl

theorem perform_square (X : MonadImpl.MonadImpl (sum (sum I A) B)) (c : I.Cmd) :
    ((Extension.forgetImpl (sum I A) B ⋙ Extension.forgetImpl I A).obj X).perform c =
      ((MonadImpl.restrictFunctor (skip I A B) ⋙ Extension.forgetImpl I B).obj X).perform c := rfl

variable (X : Model I A B T E F G)

/-- The same result applies to the other presentation using `swap.obj X`. -/
theorem left_image (P : Program (sum I A) T Q) (x y : Q × X.base.State)
    (ws : List ((E ⊕ F) ⊕ G)) :
    Runs ((P.map (inl (sum I A) B)).run (joint.obj X).handle X.base.env) x ws y ↔
      ∃ es, Runs (P.run (keepLeft.obj X).handle X.base.env) x es y ∧ es.map Sum.inl = ws :=
  Extension.memory_image (layer.obj X) P x ws y

/-- The right restriction in the original presentation, with both tags transported. -/
theorem skip_handle (t : T) (c : (sum I B).Cmd) (r : (sum I B).Reply c)
    (e : E ⊕ G) (s u : X.base.State) :
    restrict (skip I A B) (joint.obj X).handle t c r (Sum.map Sum.inl id e) s u ↔
      (keepRight.obj X).handle t c r e s u := by
  cases c <;> cases e <;> exact exists_eq_left

end Silmaril.Machine.MemInterface.V2.Sail.ResourceMix
