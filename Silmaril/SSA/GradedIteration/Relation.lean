module

public import Silmaril.SSA.GradedIteration.Outcomes
import Silmaril.Proofs.SSA.GradedIteration.Relation

/-! # Sharp bounds for finite reachability on both sides of the relational EEC model -/

@[expose] public section

namespace SSA.GradedIteration.Outcomes

open TypeModel

universe u
variable {X A B : Type u} {q r : Flags}

theorem bounded_mono {f : X → Set A} (h : q ≤ r) (hf : bounded q f) : bounded r f :=
  Silmaril.Proofs.SSA.GradedIteration.Relation.mono h hf

theorem bounded_bind {f : X → Set A} {g : X × A → Set B} (hf : bounded q f) (hg : bounded q g) :
    bounded q (Rel.bind f g) :=
  Silmaril.Proofs.SSA.GradedIteration.Relation.bind hf hg

theorem bounded_iter {f : X × A → Set (B ⊕ A)} (hq : loop q = q) (hf : bounded q f) :
    bounded q (Rel.iter f) :=
  Silmaril.Proofs.SSA.GradedIteration.Relation.iter hq hf

/-- The four grades distinguish functions, partial functions, total relations and relations. -/
def filtration : Filtration rel.{u} loop where
  allowed a _ _ := bounded a
  mono h hf := bounded_mono h hf
  pure _ _ _ _ _ := ⟨fun _ => ⟨_, rfl⟩, fun _ => Set.subsingleton_singleton⟩
  reidx u _ hf x := hf (u x)
  bind hf hg := bounded_bind hf hg
  cases hf hg := fun
    | (x, .inl a) => hf (x, a)
    | (x, .inr b) => hg (x, b)
  iter hq hf := bounded_iter hq hf

def direct : Filtration relElgot.{u}.KD loop := filtration.comap relEquivD

def label : Filtration relElgot.{u}.KL loop := filtration.comap relEquivL

def directResults (q : Flags) : (direct.fiber q).Hom X A ≃ (X → Result q A) :=
  (filtration.comapHom relEquivD q).trans (returns q)

def labelHandlers (q : Flags) : (label.fiber q).Hom (X × B) A ≃ (X → B → Result q A) :=
  (filtration.comapHom relEquivL q).trans (handlers q)

/-- This closure is the least sound bound uniform over state spaces, exits and bodies. -/
theorem iter_bound_iff :
    (∀ (X A B : Type u) (f : X × A → Set (B ⊕ A)),
      bounded q f → bounded r (Rel.iter f)) ↔ loop q ≤ r :=
  ⟨Silmaril.Proofs.SSA.GradedIteration.Relation.necessary,
    fun h _ _ _ _ hf => filtration.mono h (filtration.iterate hf)⟩

/-- A ranking argument dispenses with the extra permission for an empty exit set. -/
theorem iter_of_wellFounded {f : X × A → Set (B ⊕ A)}
    (R : A → A → Prop) (wf : WellFounded R)
    (dec : ∀ x a a', Sum.inr a' ∈ f (x, a) → R a' a)
    (hf : bounded q f) : bounded q (Rel.iter f) :=
  Silmaril.Proofs.SSA.GradedIteration.Relation.iter_of_wellFounded R wf dec hf

/-- With nonempty payload and no ambient exits there is no total handler.
Every hom in the *unrestricted* EEC computation category contains the empty
relation. Even replacing both objects cannot represent this handler space. -/
theorem no_object_representation (P Q : relModel.{u}.Obj) (h : q.1 = false) :
    ¬ Nonempty (relModel.hom P Q ≃ (PUnit.{u+1} → Result q PEmpty.{u+1})) := by
  rintro ⟨e⟩
  obtain ⟨x, _⟩ := (e (fun _ _ => False) ⟨⟩).property.1 h
  exact x.elim

end SSA.GradedIteration.Outcomes
