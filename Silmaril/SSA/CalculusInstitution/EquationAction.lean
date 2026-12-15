module

public import Silmaril.SSA.CalculusInstitution.Defs
public import Mathlib.Order.Setoid.Basic

/-!
# Institutions with native equations as sentences

Eliminate explicit signature maps when substitution is functorial on raw
equations and agrees with reduct. See `docs/projects/compilers/ssa-equations.md`.
-/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory Opposite Silmaril.Logic.Institution

universe u v j t

variable {Sign : Type u} [Category.{v} Sign]

/-- Action of signature maps on whole equations at a common judgment. -/
structure Action (L : Language.{u, j, t} Sign) where
  map : ∀ {S T}, (S ⟶ T) → Equation L S → Equation L T
  map_id : ∀ {S} (e : Equation L S), map (𝟙 S) e = e
  map_comp : ∀ {S T U} (f : S ⟶ T) (g : T ⟶ U) (e : Equation L S),
    map (f ≫ g) e = map g (map f e)

namespace Action

variable {L : Language.{u, j, t} Sign} (Q : Action L) {S T : Sign}

def inline (p : Sentence L S) : Equation L S := Q.map p.link p.equation

@[simp] theorem inline_native (e : Equation L S) : Q.inline e.native = e := Q.map_id e

theorem inline_map (f : S ⟶ T) (p : Sentence L S) :
    Q.inline (p.map f) = Q.map f (Q.inline p) :=
  Q.map_comp p.link f p.equation

/-- Identifying linked presentations with identical inlined syntax recovers precisely the
native equations. No equational theory enters this quotient. -/
def quotientEquiv (S : Sign) :
    Quotient (Setoid.ker (Q.inline (S := S))) ≃ Equation L S :=
  Setoid.quotientKerEquivOfRightInverse Q.inline Equation.native Q.inline_native

/-- The size of each fiber depends only on the judgments and terms. -/
def equations : Sign ⥤ Type (max j t) where
  obj := Equation L
  map f := ↾(Q.map f)
  map_id _ := ConcreteCategory.hom_ext _ _ Q.map_id
  map_comp f g := ConcreteCategory.hom_ext _ _ (Q.map_comp f g)

variable (A : Semantics L)

/-- A lifted native equation uses the same universe as the linked room.
There is no signature map in the native sentence. -/
def room (S : Sign) : Room :=
  ⟨ULift.{max u v} (Equation L S), A.models.obj (op S), fun M e => A.Holds M e.down⟩

variable (h : ∀ S (p : Sentence L S) M, (A.room S).Sat M p ↔ A.Holds M (Q.inline p))

/-- The ordinary institution with equations themselves as sentences. -/
def classic : ClassicInstitution Sign where
  Sen := Q.equations
  Mod := A.models
  Sat _ := A.Holds
  satisfaction f M e := (h _ ⟨_, f, e⟩ M).symm

/-- Semantic consequence with arbitrary premises can be tested entirely in the
ambient vocabulary. No injectivity of links or completeness is needed. -/
theorem classic_entails_iff (Γ : Set (Sentence L S)) (p : Sentence L S) :
    (A.room S).Entails Γ p ↔
      ((Q.classic A h).room S).Entails (Q.inline '' Γ) (Q.inline p) := by
  change (∀ M, (∀ q ∈ Γ, (A.room S).Sat M q) → (A.room S).Sat M p) ↔
    ∀ M, (∀ e ∈ Q.inline '' Γ, A.Holds M e) → A.Holds M (Q.inline p)
  simp only [Set.forall_mem_image, h]; rfl

/-- The same institution with sentences lifted for comparison with the linked one. -/
def institution : Sign ⥤ Room where
  obj := room A
  map f := ⟨fun e => ⟨Q.map f e.down⟩, A.reduct f, fun M e => (h _ ⟨_, f, e.down⟩ M).symm⟩
  map_id S := Room.hom_ext (funext fun e => congrArg ULift.up (Q.map_id e.down)) (A.reduct_id S)
  map_comp f g := Room.hom_ext (funext fun e => congrArg ULift.up (Q.map_comp f g e.down))
    (A.reduct_comp f g)

def inst : Inst := ⟨Sign, Q.institution A h⟩

/-- Inlining preserves and reflects satisfaction and leaves the whole model
category unchanged. -/
def comorphism : Inst.CoHom A.inst (Q.inst A h) where
  Φ := 𝟭 Sign
  ρ :=
    { app := fun S => ⟨fun p => ⟨Q.inline p⟩, 𝟭 _, fun M p => (h S p M).symm⟩
      naturality := fun _ _ f =>
        Room.hom_ext (funext fun p => congrArg ULift.up (Q.inline_map f p)) rfl }

theorem entails_iff (Γ : Set (Sentence L S)) (p : Sentence L S) :
    (A.room S).Entails Γ p ↔
      ((Q.institution A h).obj S).Entails ((ULift.up ∘ Q.inline) '' Γ) ⟨Q.inline p⟩ :=
  Corridor.entails_map_iff ((Q.comorphism A h).ρ.app S) (fun M => ⟨M, rfl⟩) Γ p

end Action

end Silmaril.SSA.CalculusInstitution
