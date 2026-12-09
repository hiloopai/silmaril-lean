module

public import Silmaril.Prelude.DefinednessCategory.Defs
public import Silmaril.Prelude.Definedness.Thms
import Silmaril.Proofs.Prelude.DefinednessCategory.Basic

@[expose] public section

namespace Silmaril.Prelude.DefinednessCategory

universe u

open CategoryTheory

/-- Bundle a canonical `HasDefinedness` carrier for this standalone category presentation. -/
def carrierOfCanonical (α : Type u) [HasDefinedness α] : Carrier :=
  ⟨α, IsDefined⟩

def definedObjOfCanonical (α : Type u) [HasDefinedness α] : DefinedObj :=
  ⟨carrierOfCanonical α⟩

def undefinedObjOfCanonical (α : Type u) [HasDefinedness α] : UndefinedObj :=
  ⟨carrierOfCanonical α⟩

def bothObjOfCanonical (α : Type u) [HasDefinedness α] : BothObj :=
  ⟨carrierOfCanonical α⟩

/-- Construct a definedness-category morphism from the canonical map law. -/
def definedHomOfCanonical {α β : Type u}
    [HasDefinedness α] [HasDefinedness β] (f : α → β) (h : PreservesDefined f) :
    definedObjOfCanonical α ⟶ definedObjOfCanonical β :=
  ⟨f, h⟩

/-- Construct an undefinedness-category morphism from the canonical map law. -/
def undefinedHomOfCanonical {α β : Type u}
    [HasDefinedness α] [HasDefinedness β] (f : α → β) (h : PreservesUndefined f) :
    undefinedObjOfCanonical α ⟶ undefinedObjOfCanonical β :=
  ⟨f, h⟩

/-- Construct a both-preserving morphism from the canonical map law. -/
def bothHomOfCanonical {α β : Type u}
    [HasDefinedness α] [HasDefinedness β] (f : α → β) (h : PreservesDefinedness f) :
    bothObjOfCanonical α ⟶ bothObjOfCanonical β :=
  ⟨f, h.1, h.2⟩

/-! ## Non-full comparison examples

The all-False to all-True identity map preserves definedness but does not preserve undefinedness.
The reverse map preserves undefinedness but does not preserve definedness.
-/

example :
    PreservesDefinedBy (fun _ : Bool => False) (fun _ : Bool => True) (id : Bool → Bool) := by
  intro x hx
  trivial

example :
    ¬ PreservesUndefinedBy (fun _ : Bool => False) (fun _ : Bool => True) (id : Bool → Bool) := by
  intro h
  exact h false (by trivial) trivial

example :
    PreservesUndefinedBy (fun _ : Bool => True) (fun _ : Bool => False) (id : Bool → Bool) := by
  intro x hx
  exact False.elim (hx trivial)

example :
    ¬ PreservesDefinedBy (fun _ : Bool => True) (fun _ : Bool => False) (id : Bool → Bool) := by
  intro h
  exact h false (by trivial)

instance forgetDefined_faithful : forgetDefined.Faithful :=
  ⟨fun {_ _} _ _ h => DefinedObj.Hom.ext (by
    simpa [forgetDefined] using congrArg ConcreteCategory.hom h)⟩

instance forgetUndefined_faithful : forgetUndefined.Faithful :=
  ⟨fun {_ _} _ _ h => UndefinedObj.Hom.ext (by
    simpa [forgetUndefined] using congrArg ConcreteCategory.hom h)⟩

instance forgetBoth_faithful : forgetBoth.Faithful :=
  ⟨fun {_ _} _ _ h => BothObj.Hom.ext (by
    simpa [forgetBoth] using congrArg ConcreteCategory.hom h)⟩

/-- The all-false and all-true predicate objects witness the missing hom-range conditions. -/
def allFalse : BothObj := ⟨⟨Bool, fun _ => False⟩⟩
def allTrue : BothObj := ⟨⟨Bool, fun _ => True⟩⟩

def allFalseToTrue : (bothToDefined.obj allFalse) ⟶ bothToDefined.obj allTrue :=
  ⟨id, fun _ h => False.elim h⟩

def allTrueToFalse : (bothToUndefined.obj allTrue) ⟶ bothToUndefined.obj allFalse :=
  ⟨id, fun _ h => False.elim (h trivial)⟩

theorem bothToDefined_not_full :
    ¬ ∃ g : allFalse ⟶ allTrue, bothToDefined.map g = allFalseToTrue := by
  rintro ⟨g, h⟩
  have hu := g.preservesUndefined false (by show ¬ False; trivial)
  exact hu (by trivial)

theorem bothToUndefined_not_full :
    ¬ ∃ g : allTrue ⟶ allFalse, bothToUndefined.map g = allTrueToFalse := by
  rintro ⟨g, h⟩
  have hd := g.preservesDefined true trivial
  exact hd

instance bothToDefined_faithful : bothToDefined.Faithful := ⟨fun {_ _} _ _ h => by
  exact BothObj.Hom.ext (congrArg (fun q => q.fn) h)⟩

instance bothToUndefined_faithful : bothToUndefined.Faithful := ⟨fun {_ _} _ _ h => by
  exact BothObj.Hom.ext (congrArg (fun q => q.fn) h)⟩

theorem bothToDefined_hom_range_iff {X Y : BothObj} (f : (bothToDefined.obj X) ⟶ bothToDefined.obj Y) :
    (∃ g : X ⟶ Y, bothToDefined.map g = f) ↔
      ∀ ⦃x⦄, ¬ X.D x → ¬ Y.D (f.fn x) :=
  Silmaril.Proofs.Prelude.DefinednessCategory.bothToDefined_hom_range_iff f

theorem bothToUndefined_hom_range_iff {X Y : BothObj} (f : (bothToUndefined.obj X) ⟶ bothToUndefined.obj Y) :
    (∃ g : X ⟶ Y, bothToUndefined.map g = f) ↔
      ∀ ⦃x⦄, X.D x → Y.D (f.fn x) :=
  Silmaril.Proofs.Prelude.DefinednessCategory.bothToUndefined_hom_range_iff f

theorem both_hom_iff {X Y : BothObj} (f : X → Y) :
    (∃ h : X ⟶ Y, h.fn = f) ↔
      PreservesDefinednessBy X.D Y.D f :=
  Silmaril.Proofs.Prelude.DefinednessCategory.both_hom_iff f

end Silmaril.Prelude.DefinednessCategory
