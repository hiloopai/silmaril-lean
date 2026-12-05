module

public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Category.Preorder
public import Silmaril.Formats.Email.Profile.Defs

@[expose] public section

namespace Silmaril.Formats.Email

open CategoryTheory

universe u

/-- A typed partial parser. The retention label describes its result contract;
its accepted language is determined by `parse`, not by the label. -/
structure Parser where
  Input : Type u
  Output : Type u
  retention : Retention
  parse : Input → Option Output

namespace Parser

/-- A success-preserving square. On inputs rejected by the source there is no
condition on transport or on the target's result. -/
structure Hom (p q : Parser.{u}) where
  transport : p.Input → Option q.Input
  project : p.Output → q.Output
  profile_le : q.retention ≤ p.retention
  preserves : ∀ {x y}, p.parse x = some y → (transport x).bind q.parse = some (project y)

namespace Hom

def identity (p : Parser.{u}) : Hom p p where
  transport := some
  project := id
  profile_le := le_rfl
  preserves h := h

def compose {p q r : Parser.{u}} (f : Hom p q) (g : Hom q r) : Hom p r where
  transport x := (f.transport x).bind g.transport
  project x := g.project (f.project x)
  profile_le := g.profile_le.trans f.profile_le
  preserves h := by
    obtain ⟨z, hz, hq⟩ := Option.bind_eq_some_iff.mp (f.preserves h)
    simpa [hz] using g.preserves hq

end Hom

instance : Category Parser.{u} where
  Hom := Hom
  id := Hom.identity
  comp := Hom.compose
  id_comp f := by cases f; rfl
  comp_id f := by cases f; simp [Hom.compose, Hom.identity]
  assoc f g h := by cases f; cases g; cases h; simp [Hom.compose, Option.bind_assoc]

/-- Keep exactly the acceptance behavior and discard the result. -/
def acceptance (p : Parser.{u}) : Parser.{u} :=
  ⟨p.Input, ULift.{u} Unit, ⊥, fun x => (p.parse x).map (fun _ => ⟨()⟩)⟩

def toAcceptance (p : Parser.{u}) : p ⟶ p.acceptance where
  transport := some
  project _ := ⟨()⟩
  profile_le := bot_le
  preserves h := by change (p.parse _).map _ = _; rw [h]; rfl

/-- Forget the transports and projections. Arrows point from richer retention
to poorer retention, hence the order dual. -/
def retentionFunctor : Parser.{u} ⥤ Retentionᵒᵈ where
  obj p := p.retention
  map f := homOfLE f.profile_le
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end Parser
end Silmaril.Formats.Email
