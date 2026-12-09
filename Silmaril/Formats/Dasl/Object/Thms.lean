module

public import Silmaril.Formats.Dasl.Object.Defs
import Silmaril.Proofs.Formats.Dasl.Object

/-!
# Laws for DASL object carriers

Round trips with the general DASL carrier, renaming and erasure laws, the domain and
transport laws of the three named PERs, and the category laws of
`NamedObject.Format`.

Summary of transport along a renaming `names : Name → Next`:

| PER       | preserved by          | reflected by               |
|-----------|-----------------------|----------------------------|
| `exact`   | every renaming        | exactly the injective ones |
| `linked`  | every renaming        | exactly the injective ones |
| `erased`  | every renaming        | every renaming             |
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser

variable {Name Next Last : Type}

/-! ## The general DASL carrier -/

theorem Named.rename_injective {names : Name → Next} (injective : Function.Injective names) :
    Function.Injective (Named.rename names) :=
  Proofs.Formats.Dasl.Object.named_rename_injective injective

/-- Erasing `Unit` names changes nothing. -/
@[simp] theorem Named.erase_unit (tree : Named Unit) : tree.erase = tree :=
  Proofs.Formats.Dasl.Object.erase_unit tree

namespace ValueObject

@[simp] theorem ofValue?_toValue (object : ValueObject) : ofValue? object.toValue = some object := by
  cases object <;> rfl

theorem toValue_of_ofValue? {value : Value} {object : ValueObject} (h : ofValue? value = some object) :
    object.toValue = value := by
  cases value <;> simp [ofValue?] at h <;> subst h <;> rfl

theorem toValue_injective : Function.Injective toValue := fun left right h =>
  Option.some.inj ((ofValue?_toValue left).symm.trans (h ▸ ofValue?_toValue right))

@[simp] theorem exact_rel {left right : ValueObject} : exact.rel left right ↔ left = right := Iff.rfl

@[simp] theorem erase_toUnit (object : ValueObject) : object.toUnit.erase = object := by
  cases object <;> simp [toUnit, NamedObject.erase]

@[simp] theorem toUnit_erase (object : NamedObject Unit) : object.erase.toUnit = object := by
  cases object <;> simp [toUnit, NamedObject.erase]

/-- Unnamed objects are the `Unit`-named ones. -/
def unitEquiv : ValueObject ≃ NamedObject Unit :=
  ⟨toUnit, NamedObject.erase, erase_toUnit, toUnit_erase⟩

end ValueObject

namespace NamedObject

/-! ## Constructors, views and round trips -/

@[simp] theorem rename_obj (names : Name → Next) (name : Name) (target : Named Name) :
    (obj name target).rename names = obj (names name) (target.rename names) := rfl

@[simp] theorem rename_blob (names : Name → Next) (name : Name) (bytes : ByteArray) :
    (blob name bytes).rename names = blob (names name) bytes := rfl

@[simp] theorem erase_obj (name : Name) (target : Named Name) :
    (obj name target).erase = .obj target.erase := rfl

@[simp] theorem erase_blob (name : Name) (bytes : ByteArray) : (blob name bytes).erase = .blob bytes := rfl

@[simp] theorem ofNamed?_toNamed (object : NamedObject Name) : ofNamed? object.toNamed = some object := by
  cases object <;> rfl

theorem toNamed_of_ofNamed? {tree : Named Name} {object : NamedObject Name}
    (h : ofNamed? tree = some object) : object.toNamed = tree := by
  cases tree <;> simp [ofNamed?] at h <;> subst h <;> rfl

theorem toNamed_injective : Function.Injective (toNamed (Name := Name)) := fun left right h =>
  Option.some.inj ((ofNamed?_toNamed left).symm.trans (h ▸ ofNamed?_toNamed right))

@[simp] theorem name_rename (names : Name → Next) (object : NamedObject Name) :
    (object.rename names).name = names object.name := by
  cases object <;> rfl

@[simp] theorem toNamed_rename (names : Name → Next) (object : NamedObject Name) :
    (object.rename names).toNamed = object.toNamed.rename names := by
  cases object <;> rfl

@[simp] theorem ofNamed?_rename (names : Name → Next) (tree : Named Name) :
    ofNamed? (tree.rename names) = (ofNamed? tree).map (rename names) := by
  cases tree <;> rfl

/-- Erasing then embedding is erasing the embedded tree. -/
@[simp] theorem toValue_erase (object : NamedObject Name) : object.erase.toValue = object.toNamed.erase := by
  cases object <;> rfl

@[simp] theorem ofValue?_erase (tree : Named Name) :
    ValueObject.ofValue? tree.erase = (ofNamed? tree).map erase := by
  cases tree <;> rfl

attribute [simp] rename_id erase_rename link_rename

/-- A renaming of objects is injective exactly when the map on names is. -/
theorem rename_injective_iff {names : Name → Next} :
    Function.Injective (rename names) ↔ Function.Injective names :=
  Proofs.Formats.Dasl.Object.rename_injective_iff

/-- Two names with the same image give two different objects with the same renaming. -/
theorem rename_collapse {names : Name → Next} {left right : Name} (different : left ≠ right)
    (same : names left = names right) (bytes : ByteArray) :
    blob left bytes ≠ blob right bytes ∧ (blob left bytes).rename names = (blob right bytes).rename names :=
  ⟨fun h => different (blob.inj h).1, by simp [same]⟩

/-! ## Name-sensitive equality -/

@[simp] theorem exact_rel {left right : NamedObject Name} : (exact Name).rel left right ↔ left = right :=
  Iff.rfl

theorem exact_dom (object : NamedObject Name) : object ∈ (exact Name).Dom := rfl

/-- Every renaming preserves `exact`. -/
theorem exact_rename (names : Name → Next) {left right : NamedObject Name} (h : (exact Name).rel left right) :
    (exact Next).rel (left.rename names) (right.rename names) := congrArg _ h

/-- A renaming reflects `exact` for all objects exactly when it is injective. -/
theorem exact_reflect_iff {names : Name → Next} :
    (∀ left right : NamedObject Name,
      (exact Next).rel (left.rename names) (right.rename names) → (exact Name).rel left right) ↔
    Function.Injective names :=
  ⟨fun h => rename_injective_iff.mp fun left right => h left right,
    fun h left right => rename_injective_iff.mpr h (a₁ := left) (a₂ := right)⟩

theorem exact_rename_iff {names : Name → Next} (injective : Function.Injective names)
    {left right : NamedObject Name} :
    (exact Next).rel (left.rename names) (right.rename names) ↔ (exact Name).rel left right :=
  (rename_injective_iff.mpr injective).eq_iff

/-! ## Deliberate name erasure -/

@[simp] theorem ofValuePER_rel {P : ValueObject.Format} {left right : NamedObject Name} :
    (ofValuePER Name P).rel left right ↔ P.rel left.erase right.erase := Iff.rfl

theorem ofValuePER_mono {P Q : ValueObject.Format} (h : P ≤ Q) : ofValuePER Name P ≤ ofValuePER Name Q :=
  fun s t => h s.erase t.erase

/-- Every renaming preserves and reflects a pulled-back format. -/
@[simp] theorem ofValuePER_rename_iff {P : ValueObject.Format} (names : Name → Next)
    {left right : NamedObject Name} :
    (ofValuePER Next P).rel (left.rename names) (right.rename names) ↔ (ofValuePER Name P).rel left right := by
  simp

/-- On `Unit` names the pulled-back format is the unnamed one. -/
theorem ofValuePER_unit_iff {P : ValueObject.Format} {left right : ValueObject} :
    (ofValuePER Unit P).rel left.toUnit right.toUnit ↔ P.rel left right := by
  simp

@[simp] theorem erased_rel {left right : NamedObject Name} :
    (erased Name).rel left right ↔ left.erase = right.erase := Iff.rfl

theorem erased_dom (object : NamedObject Name) : object ∈ (erased Name).Dom := rfl

theorem erased_rename_iff (names : Name → Next) {left right : NamedObject Name} :
    (erased Next).rel (left.rename names) (right.rename names) ↔ (erased Name).rel left right :=
  ofValuePER_rename_iff names

/-- Object names, top-level and nested, are not observed. -/
theorem erased_obj_iff {left right : Name} {first second : Named Name} :
    (erased Name).rel (obj left first) (obj right second) ↔ first.erase = second.erase := by
  simp

/-- Blob names are not observed; blob bytes are. -/
theorem erased_blob_iff {left right : Name} {first second : ByteArray} :
    (erased Name).rel (blob left first) (blob right second) ↔ first = second := by
  simp

/-- The object/blob kind is observed. -/
theorem not_erased_obj_blob {left right : Name} {target : Named Name} {bytes : ByteArray} :
    ¬ (erased Name).rel (obj left target) (blob right bytes) := by
  simp

theorem exact_le_erased : exact Name ≤ erased Name := fun _ _ h => congrArg erase h

/-- With two different names, erasure relates strictly more objects. -/
theorem exact_lt_erased {left right : Name} (different : left ≠ right) : exact Name < erased Name :=
  lt_of_le_of_ne exact_le_erased fun h => different <| (blob.inj <| (congrArg CarrierPER.rel h ▸
    (erased_blob_iff.mpr rfl : (erased Name).rel (blob left .empty) (blob right .empty)))).1

/-- On `Unit` names, erasure loses nothing. -/
theorem erased_unit : erased Unit = exact Unit :=
  CarrierPER.ext <| funext₂ fun left right => propext
    ⟨fun h => by simpa using congrArg ValueObject.toUnit (erased_rel.mp h), fun h => congrArg erase h⟩

/-! ## Links: kind and top-level name -/

@[simp] theorem linked_rel {left right : NamedObject Name} :
    (linked Name).rel left right ↔ left.link = right.link := Iff.rfl

theorem linked_obj_iff {left right : Name} {first second : Named Name} :
    (linked Name).rel (obj left first) (obj right second) ↔ left = right := by
  simp [link]

theorem linked_rename (names : Name → Next) {left right : NamedObject Name} (h : (linked Name).rel left right) :
    (linked Next).rel (left.rename names) (right.rename names) := by
  simpa using congrArg (Link.map names) h

theorem linked_rename_iff {names : Name → Next} (injective : Function.Injective names)
    {left right : NamedObject Name} :
    (linked Next).rel (left.rename names) (right.rename names) ↔ (linked Name).rel left right := by
  refine ⟨fun h => ?_, linked_rename names⟩
  simp only [linked_rel, link_rename] at h ⊢
  cases hl : left.link <;> cases hr : right.link <;> simp_all [Link.map, injective.eq_iff]

theorem exact_le_linked : exact Name ≤ linked Name := fun _ _ h => congrArg link h

/-! ## The category of named formats -/

namespace Format

@[simp] theorem id_names (X : Format) : (𝟙 X : X ⟶ X).names = .refl X.Name := rfl

@[simp] theorem comp_names {X Y Z : Format} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).names = f.names.trans g.names := rfl

@[ext] theorem hom_ext {X Y : Format} {f g : X ⟶ Y} (h : f.names = g.names) : f = g := Hom.ext h

@[simp] theorem fixed_map_names {Name : Type} {P Q : FixedFormat Name} (h : P ⟶ Q) :
    ((fixed Name).map h).names = .refl Name := rfl

@[simp] theorem toPerObj_obj (X : Format) : toPerObj.obj X = ⟨NamedObject X.Name, X.per⟩ := rfl

@[simp] theorem toPerObj_map_toFun {X Y : Format} (f : X ⟶ Y) :
    (toPerObj.map f).toFun = rename f.names := rfl

/-- Renaming determines the injection: forgetting to `PerObj` is faithful. -/
instance : toPerObj.Faithful where
  map_injective {_ _} {f g} h := hom_ext <| Function.Embedding.ext fun name => by
    simpa using congrFun (congrArg PerObj.Hom.toFun h) (blob name .empty)

/-- The inclusion of a fixed name type is faithful. -/
instance (Name : Type) : (fixed Name).Faithful where
  map_injective _ := Subsingleton.elim _ _

end Format

@[simp] theorem exactHom_comp {Name Next Last : Type} (first : Name ↪ Next) (second : Next ↪ Last) :
    exactHom first ≫ exactHom second = exactHom (first.trans second) := rfl

@[simp] theorem erasedHom_comp {Name Next Last : Type} (first : Name ↪ Next) (second : Next ↪ Last) :
    erasedHom first ≫ erasedHom second = erasedHom (first.trans second) := rfl

@[simp] theorem linkedHom_comp {Name Next Last : Type} (first : Name ↪ Next) (second : Next ↪ Last) :
    linkedHom first ≫ linkedHom second = linkedHom (first.trans second) := rfl

@[simp] theorem exactHom_refl (Name : Type) : exactHom (.refl Name) = 𝟙 (exactFormat Name) := rfl

/-- A morphism out of an exact format into an exact format also reflects equality. -/
theorem exactHom_reflects {Name Next : Type} (f : exactFormat Name ⟶ exactFormat Next)
    {left right : NamedObject Name} (h : left.rename f.names = right.rename f.names) : left = right :=
  rename_injective_iff.mpr f.names.injective h

/-- `erase` commutes with renaming along any injection. -/
theorem eraseHom_naturality (P : ValueObject.Format) {Name Next : Type} (names : Name ↪ Next) :
    Format.toPerObj.map (ofValueHom P names) ≫ eraseHom P Next = eraseHom P Name :=
  PerObj.Hom.ext (funext (erase_rename names))

@[simp] theorem ofValue_obj (Name : Type) (P : ValueObject.Format) : (ofValue Name).obj P = ofValuePER Name P :=
  rfl

end NamedObject

end Silmaril.Formats.Dasl
