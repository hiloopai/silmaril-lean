module

public import Silmaril.Formats.Dasl.Object.View.Defs
public import Silmaril.Formats.Dasl.Object.Thms
public import Silmaril.Formats.Parser.Per.Thms

/-!
# Laws for the object view

* The view relates a tree to an object exactly when the object embeds as that tree
  (`view_iff`), so its domain is the object-rooted trees.
* Its generated PER (`ParseAST.per`) on the general carrier is equality on that
  domain (`per_view_iff`); pulled back along `toNamed` it is the name-sensitive
  `exact` (`pull_view`).
* The erased view's PER relates object-rooted trees with equal erasures
  (`per_erasedView_iff`); pulled back along `toNamed` it is `erased`
  (`pull_erasedView`). It contains the view's PER (`per_view_le_erasedView`).
* Renaming squares compose as maps on names (`renameSquare_id`, `renameSquare_comp`)
  and erasure is natural (`renameSquare_comp_eraseSquare`), so transport of the
  view PER along renaming and erasure is `ParseAST.Hom.per_map`.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser

namespace ValueObject

theorem view_iff {value : Value} {object : ValueObject} : view value object ↔ object.toValue = value :=
  ⟨toValue_of_ofValue?, fun h => h ▸ ofValue?_toValue object⟩

theorem mem_domain_view {value : Value} :
    value ∈ ParseAST.domain view ↔ ∃ object : ValueObject, object.toValue = value :=
  exists_congr fun _ => view_iff

/-- On values, the view PER is equality of object-rooted values. -/
theorem per_view_iff {left right : Value} :
    ParseAST.per view left right ↔ left = right ∧ left ∈ ParseAST.domain view := by
  refine (ParseAST.per_ofPartial _ _ _).trans ?_
  exact ⟨fun ⟨_, hl, hr⟩ => ⟨(toValue_of_ofValue? hl).symm.trans (toValue_of_ofValue? hr), _, hl⟩,
    fun ⟨same, object, hl⟩ => ⟨object, hl, same ▸ hl⟩⟩

theorem per_view_toValue {left right : ValueObject} :
    ParseAST.per view left.toValue right.toValue ↔ left = right := by
  refine (ParseAST.per_ofPartial _ _ _).trans ?_; simp [eq_comm]

end ValueObject

namespace NamedObject

variable {Name Next Last : Type}

theorem view_iff {tree : Named Name} {object : NamedObject Name} :
    view Name tree object ↔ object.toNamed = tree :=
  ⟨toNamed_of_ofNamed?, fun h => h ▸ ofNamed?_toNamed object⟩

theorem mem_domain_view {tree : Named Name} :
    tree ∈ ParseAST.domain (view Name) ↔ ∃ object : NamedObject Name, object.toNamed = tree :=
  exists_congr fun _ => view_iff

/-- Inline data is outside the view: it is related to nothing. -/
theorem not_per_view_null (tree : Named Name) : ¬ ParseAST.per (view Name) .null tree := by
  intro h; obtain ⟨_, h, _⟩ := (ParseAST.per_ofPartial _ _ _).mp h; cases h

/-- On the general carrier, the view PER is equality of object-rooted trees. -/
theorem per_view_iff {left right : Named Name} :
    ParseAST.per (view Name) left right ↔ left = right ∧ left ∈ ParseAST.domain (view Name) := by
  refine (ParseAST.per_ofPartial _ _ _).trans ?_
  exact ⟨fun ⟨_, hl, hr⟩ => ⟨(toNamed_of_ofNamed? hl).symm.trans (toNamed_of_ofNamed? hr), _, hl⟩,
    fun ⟨same, object, hl⟩ => ⟨object, hl, same ▸ hl⟩⟩

/-- Pulled back along `toNamed`, the view PER is the name-sensitive `exact`. -/
theorem pull_view : CarrierPER.ofPER ((ParseAST.perOf (view Name)).toPER.pull toNamed) = exact Name :=
  CarrierPER.ext <| funext₂ fun left right => propext <| by
    change ParseAST.per (view Name) left.toNamed right.toNamed ↔ left = right
    refine (ParseAST.per_ofPartial _ _ _).trans ?_; simp [eq_comm]

theorem per_erasedView_iff {left right : Named Name} :
    ParseAST.per (erasedView Name) left right ↔
      left.erase = right.erase ∧ left.erase ∈ ParseAST.domain ValueObject.view := by
  change ParseAST.per (ParseAST.ofPartial fun tree : Named Name => ValueObject.ofValue? tree.erase) left right ↔ _
  rw [ParseAST.per_ofPartial]
  exact ⟨fun ⟨_, hl, hr⟩ =>
      ⟨(ValueObject.toValue_of_ofValue? hl).symm.trans (ValueObject.toValue_of_ofValue? hr), _, hl⟩,
    fun ⟨same, object, hl⟩ => ⟨object, hl, same ▸ hl⟩⟩

/-- Pulled back along `toNamed`, the erased view's PER is the name-erasing `erased`. -/
theorem pull_erasedView : CarrierPER.ofPER ((ParseAST.perOf (erasedView Name)).toPER.pull toNamed) = erased Name :=
  CarrierPER.ext <| funext₂ fun left right => propext <| by
    change ParseAST.per (ParseAST.ofPartial fun tree : Named Name => ValueObject.ofValue? tree.erase)
      left.toNamed right.toNamed ↔ left.erase = right.erase
    refine (ParseAST.per_ofPartial _ _ _).trans ?_; simp [eq_comm]

/-- Erasing the names before viewing relates at least as much as viewing. -/
theorem per_view_le_erasedView : ParseAST.per (view Name) ≤ ParseAST.per (erasedView Name) :=
  ParseAST.per_le_of_sound (f := erase) fun tree object h => by
    change ValueObject.ofValue? tree.erase = some object.erase
    rw [ofValue?_erase, show ofNamed? tree = some object from h]; rfl

/-! ## Renaming and erasure squares -/

@[simp] theorem renameSquare_carrier (names : Name → Next) :
    (renameSquare names).carrier = Named.rename names := rfl

@[simp] theorem renameSquare_ast (names : Name → Next) : (renameSquare names).ast = rename names := rfl

@[simp] theorem eraseSquare_carrier (Name : Type) : (eraseSquare Name).carrier = Named.erase := rfl

@[simp] theorem eraseSquare_ast (Name : Type) : (eraseSquare Name).ast = erase := rfl

theorem renameSquare_id : renameSquare (id : Name → Name) = 𝟙 (viewObj Name) :=
  ParseAST.Hom.ext (funext Named.rename_id) (funext rename_id)

theorem renameSquare_comp (first : Name → Next) (second : Next → Last) :
    renameSquare first ≫ renameSquare second = renameSquare (second ∘ first) :=
  ParseAST.Hom.ext (funext (Named.rename_comp first second)) (funext (rename_comp first second))

theorem renameSquare_comp_eraseSquare (names : Name → Next) :
    renameSquare names ≫ eraseSquare Next = eraseSquare Name :=
  ParseAST.Hom.ext (funext (Named.erase_rename names)) (funext (erase_rename names))

/-- Every renaming transports the view PER. -/
theorem per_view_rename (names : Name → Next) {left right : Named Name}
    (h : ParseAST.per (view Name) left right) :
    ParseAST.per (view Next) (left.rename names) (right.rename names) :=
  ParseAST.Hom.per_map (renameSquare names) h

/-- Erasure transports the view PER to the unnamed view PER. -/
theorem per_view_erase {left right : Named Name} (h : ParseAST.per (view Name) left right) :
    ParseAST.per ValueObject.view left.erase right.erase :=
  ParseAST.Hom.per_map (eraseSquare Name) h

@[simp] theorem perFunctor_map_renameSquare (names : Name → Next) :
    (ParseAST.perFunctor.map (renameSquare names)).toFun = Named.rename names := rfl

end NamedObject

end Silmaril.Formats.Dasl
