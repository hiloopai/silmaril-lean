module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.Native.Model.Defs

/-! # Outward ΛSSA validity with declared-pure primitives

`Endpoint.Valid` compares the native region arrows of two outward ΛSSA
endpoints over the atom-free structural types, with every primitive
effectful. `Endpoint.ValidAt pe` is the same comparison over any type
formers and any purity test `pe`: the model class is the one of the repaired
LetCase validity `Stop.Pure.ValidAt pe` (coherent, shared-tensor,
central-unit strong Elgot Freyd models with objects in `Type 1` and homs in
`Type`, declared-pure primitives interpreted by value morphisms), restricted
to models whose native region witnesses are coherent, as `Endpoint.Valid`
requires.

`Code.endpoint` writes existing structured acyclic code as an outward
endpoint.
-/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Native

open CategoryTheory CategoryTheory.Limits
open LambdaSSA.Semantics.Categorical (denoteRegion RegionTypingCoherent)
open LetIter.Semantics.Categorical (TypeModel InstructionModel TypingCoherent)
open scoped MonoidalCategory

section Validity

variable {τ Φ ε : Type} [TypeFormers τ] [HasTy Φ τ] [HasEff Φ ε] {n : Nat} {β : BoundCtx τ n} {A : τ}

/-- Equality of the native region arrows in every model of the repaired
class at purity test `pe` whose region witnesses are coherent. -/
def Endpoint.ValidAt (pe : ε) (p q : Endpoint Φ β A) : Prop :=
  ∀ {V C : Type 1} [Category.{0} V] [Category.{0} C]
    [CartesianMonoidalCategory V] [SymmetricCategory V]
    [PremonoidalCategory C] [SymmetricPremonoidalCategory C]
    [HasFiniteCoproducts V] [HasFiniteCoproducts C]
    [DistributiveTensor V] [DistributivePremonoidalCategory C]
    [Iteration C] [ElgotCategory C] (J : V ⥤ C)
    [StrongElgotFreydCategory J] [FreydCategory.CentralUnit J]
    (M : TypeModel τ V) [InstructionModel J M Φ] [RegionTypingCoherent (Φ := Φ) J M],
    TypingCoherent (ν := Empty) J M Φ →
    (∀ X Y : V, ∃ h : J.obj X ⊗ J.obj Y = J.obj (X ⊗ Y),
      Functor.StrongPremonoidal.tensorIso (J := J) X Y = eqToIso h) →
    (∀ f : Φ, IsPure pe f → ∃ g : M.obj (instrSrc f) ⟶ M.obj (instrTrg f),
      InstructionModel.denote (J := J) (M := M) f = J.map g) →
    denoteRegion J M p.typed = denoteRegion J M q.typed

end Validity

end Silmaril.Isotope.LambdaSSA.Acyclic.Native

namespace Silmaril.Isotope.LambdaSSA.Acyclic.Code

open Native (Outward Endpoint)

universe u v

variable {τ : Type u} [TypeFormers τ] {Φ : Type v} [HasTy Φ τ]

/-- Written structured code is outward at its exit. -/
theorem toSSA_outward : {n : Nat} → {β : BoundCtx τ n} → {A : τ} → (c : Code Φ β A) → (exit : Nat) →
    Outward exit (c.toSSA exit)
  | _, _, _, .br _, _ => .br _
  | _, _, _, .let₁ _ b, e => .let₁ _ (toSSA_outward b e)
  | _, _, _, .let₂ _ b, e => .let₂ _ (toSSA_outward b e)
  | _, _, _, .case _ l r, e => .case _ (toSSA_outward l e) (toSSA_outward r e)
  | _, _, _, .join en bl, e => .join (toSSA_outward en 0) (toSSA_outward bl (e + 1))

/-- Structured acyclic code, written as an outward endpoint at exit `0`. -/
def endpoint {n : Nat} {β : BoundCtx τ n} {A : τ} (c : Code Φ β A) : Endpoint Φ β A :=
  ⟨c.toSSA 0, c.toSSA_hasType rfl, c.toSSA_outward 0⟩

end Silmaril.Isotope.LambdaSSA.Acyclic.Code
