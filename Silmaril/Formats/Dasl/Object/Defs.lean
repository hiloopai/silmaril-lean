module

public import Silmaril.Formats.Dasl.Renaming.Thms
public import Silmaril.Formats.Parser.Per.Defs
public import Mathlib.Logic.Embedding.Basic

/-!
# DASL object carriers

This topic names the carrier of DASL **objects**: the content-addressed `obj` and
`blob` edges of the data model in `Silmaril.Formats.Dasl.Defs`. It is a narrower
carrier than the general DASL carrier `Tree Ref Name`, whose other constructors
(`dict`, `list`, scalars, unresolved `ref`) are inline data.

## Interpretation

The two forms are read off the existing constructors, with the same data:

* **Unnamed** (`ValueObject`): `.obj target` and `.blob bytes`. These are
  `Value.obj target` and `Value.blob bytes` of `Value = Tree Empty Unit`, where the
  repository encodes an erased name as `Unit`. The target of an object is a fully
  expanded `Value`; a blob carries its exact bytes.
* **Named** (`NamedObject Name`): `.obj name target` and `.blob name bytes`. These
  are `Tree.obj name target` and `Tree.blob name bytes` of `Named Name =
  Tree Empty Name`. `Name` is the abstract CAS name type; nothing is assumed about
  it (no decidable equality, no hashing).

**Where the names live.** A name is attached to *each* object or blob edge, not to
a separate table: the top-level edge has its own `name`, and every object or blob
edge nested inside an object's `target` has its own name of the same type. A
renaming `names : Name → Next` therefore acts on all of them at once, exactly as
`Named.rename` (`Tree.map id names`) does, and leaves blob bytes and inline data
unchanged. Stores (`Store Name`) and their binding conditions are separate
structures (`Silmaril.Formats.Dasl.Renaming`); this carrier does not assume one.

Related existing carriers that are *not* this one: `Measure.Block Name` is a store
entry whose object value is a `Shallow` view (targets replaced by links), and
`LinkedSet.Item Object` is parametric in an arbitrary object type. `Link Name`
(`NamedObject.link`) is the name-and-kind of an object without its content.

## Formats

A *format* on a carrier is a partial equivalence relation, as in
`Silmaril.Formats.Parser.Per` (`CarrierPER`, `PerObj`).

* `ValueObject.Format` and `NamedObject.FixedFormat Name` are PERs on a fixed
  carrier, ordered by inclusion (posetal categories, as `CarrierPER S` is).
* `NamedObject.Format` lets the name type vary. A morphism is an **injection on
  names** (`Name ↪ Next`) whose renaming sends related objects to related objects;
  identity is `Function.Embedding.refl` and composition is
  `Function.Embedding.trans`. `NamedObject.Format.fixed Name` includes the
  fixed-name category, sending an inclusion to the identity injection.
* `NamedObject.Format.toPerObj` forgets to `PerObj` (carrier `NamedObject Name`,
  carrier map `rename`), and `NamedObject.Format.names` to the name type.

Three PERs on named objects, with their laws in `Thms`:

* `NamedObject.exact`: equality. It is **name-sensitive**: transported and
  reflected by injective renamings, but not by non-injective ones.
* `NamedObject.erased`: equality after `erase`. It **deliberately erases names**:
  every renaming, injective or not, preserves and reflects it. Object/blob kind,
  object targets up to names, and blob bytes are still observed.
* `NamedObject.linked`: equality of the `Link` (kind and top-level name). It ignores
  content and nested names.

`NamedObject.ofValue Name P` pulls an unnamed format `P` back along `erase`; this is
the justified map between unnamed and named formats. (Pushing a PER forward along
the non-injective `erase` does not give a PER in general, so there is no functor in
the other direction.) `NamedObject.eraseHom` is the corresponding `PerObj` map.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl

open CategoryTheory Silmaril.Formats.Parser

/-! ## Carriers -/

/-- An unnamed DASL object: an object edge with its fully expanded target, or a blob
edge with its bytes. The `Value.obj` and `Value.blob` forms. -/
inductive ValueObject where
  | obj (target : Value)
  | blob (bytes : ByteArray)

/-- A named DASL object: an object or blob edge carrying its name and its target
(`Named Name`, whose nested edges carry names of the same type) or its bytes. The
`Tree.obj` and `Tree.blob` forms of `Named Name`. -/
inductive NamedObject (Name : Type) where
  | obj (name : Name) (target : Named Name)
  | blob (name : Name) (bytes : ByteArray)

namespace ValueObject

/-- The object as a general DASL value. -/
def toValue : ValueObject → Value
  | .obj target => Tree.obj () target
  | .blob bytes => Tree.blob () bytes

/-- The object view of a DASL value: defined exactly on `obj` and `blob` roots. -/
def ofValue? : Value → Option ValueObject
  | Tree.obj _ target => some (.obj target)
  | Tree.blob _ bytes => some (.blob bytes)
  | _ => none

/-- The repository's `Unit`-named form of an unnamed object. -/
def toUnit : ValueObject → NamedObject Unit
  | .obj target => .obj () target
  | .blob bytes => .blob () bytes

end ValueObject

namespace NamedObject

variable {Name Next Last : Type}

/-- The name of the top-level edge. -/
def name : NamedObject Name → Name
  | .obj name _ => name
  | .blob name _ => name

/-- The kind and top-level name, as a DASL link. -/
def link : NamedObject Name → Link Name
  | .obj name _ => .obj name
  | .blob name _ => .blob name

/-- The object as a general named DASL tree. -/
def toNamed : NamedObject Name → Named Name
  | .obj name target => .obj name target
  | .blob name bytes => .blob name bytes

/-- The object view of a named DASL tree: defined exactly on `obj` and `blob` roots. -/
def ofNamed? : Named Name → Option (NamedObject Name)
  | Tree.obj name target => some (.obj name target)
  | Tree.blob name bytes => some (.blob name bytes)
  | _ => none

/-- Rename the top-level edge and every nested edge; blob bytes are unchanged. -/
def rename (names : Name → Next) : NamedObject Name → NamedObject Next
  | .obj name target => .obj (names name) (target.rename names)
  | .blob name bytes => .blob (names name) bytes

/-- Forget every name. -/
def erase : NamedObject Name → ValueObject
  | .obj _ target => .obj target.erase
  | .blob _ bytes => .blob bytes

theorem rename_id (object : NamedObject Name) : object.rename id = object := by
  cases object <;> simp [rename]

theorem rename_comp (first : Name → Next) (second : Next → Last) (object : NamedObject Name) :
    (object.rename first).rename second = object.rename (second ∘ first) := by
  cases object <;> simp [rename, Named.rename_comp]

theorem rename_refl (object : NamedObject Name) : object.rename (Function.Embedding.refl Name) = object :=
  rename_id object

theorem rename_trans (first : Name ↪ Next) (second : Next ↪ Last) (object : NamedObject Name) :
    object.rename (first.trans second) = (object.rename first).rename second :=
  (rename_comp first second object).symm

theorem erase_rename (names : Name → Next) (object : NamedObject Name) :
    (object.rename names).erase = object.erase := by
  cases object <;> simp [rename, erase]

theorem link_rename (names : Name → Next) (object : NamedObject Name) :
    (object.rename names).link = object.link.map names := by
  cases object <;> rfl

end NamedObject

/-! ## PERs on a carrier -/

namespace ObjectPER

/-- Pull a PER back along a carrier function. -/
def pull {S T : Type} (f : S → T) (P : CarrierPER T) : CarrierPER S :=
  ⟨fun s t => P.rel (f s) (f t), fun _ _ h => P.symm h, fun _ _ _ h k => P.trans h k⟩

/-- Equality, as a PER. -/
def equal (S : Type) : CarrierPER S :=
  ⟨Eq, fun _ _ h => h.symm, fun _ _ _ h k => h.trans k⟩

end ObjectPER

/-! ## Unnamed formats -/

/-- A format on unnamed objects; morphisms are inclusions. -/
abbrev ValueObject.Format := CarrierPER ValueObject

/-- Equality of unnamed objects. -/
def ValueObject.exact : ValueObject.Format := ObjectPER.equal ValueObject

/-! ## Named formats -/

namespace NamedObject

/-- A format on named objects with a fixed name type; morphisms are inclusions. -/
abbrev FixedFormat (Name : Type) := CarrierPER (NamedObject Name)

/-- Name-sensitive equality. -/
def exact (Name : Type) : FixedFormat Name := ObjectPER.equal (NamedObject Name)

/-- An unnamed format pulled back along `erase`: names are deliberately ignored. -/
def ofValuePER (Name : Type) (P : ValueObject.Format) : FixedFormat Name := ObjectPER.pull erase P

/-- Equality after erasing all names. -/
def erased (Name : Type) : FixedFormat Name := ofValuePER Name ValueObject.exact

/-- Equality of kind and top-level name. -/
def linked (Name : Type) : FixedFormat Name := ObjectPER.pull link (ObjectPER.equal (Link Name))

/-- Pulling back along `erase` is monotone, hence a functor of posetal categories. -/
def ofValue (Name : Type) : ValueObject.Format ⥤ FixedFormat Name :=
  Monotone.functor (f := ofValuePER Name) fun _ _ h s t => h (erase s) (erase t)

/-- A format on named objects whose name type may vary. -/
structure Format : Type 1 where
  /-- The name type. -/
  Name : Type
  /-- The PER on named objects. -/
  per : FixedFormat Name

/-- An injection on names whose renaming preserves the PER. -/
@[ext] structure Format.Hom (X Y : Format) : Type where
  /-- The injection on names. -/
  names : X.Name ↪ Y.Name
  map_rel : ∀ ⦃s t⦄, X.per.rel s t → Y.per.rel (s.rename names) (t.rename names)

instance Format.instCategory : Category.{0} Format where
  Hom := Format.Hom
  id X := ⟨.refl X.Name, fun s t h => by rwa [rename_refl, rename_refl]⟩
  comp f g := ⟨f.names.trans g.names, fun s t h => by
    rw [rename_trans, rename_trans]; exact g.map_rel (f.map_rel h)⟩

namespace Format

/-- A fixed name type: an inclusion of PERs goes to the identity injection. -/
def fixed (Name : Type) : FixedFormat Name ⥤ Format where
  obj P := ⟨Name, P⟩
  map h := ⟨.refl Name, fun s t hst => by rw [rename_refl, rename_refl]; exact leOfHom h s t hst⟩

/-- Forget to a carrier with a PER; an injection goes to its renaming. -/
def toPerObj : Format ⥤ PerObj.{0} where
  obj X := ⟨NamedObject X.Name, X.per⟩
  map f := ⟨rename f.names, f.map_rel⟩
  map_id _ := PerObj.Hom.ext (funext rename_id)
  map_comp _ _ := PerObj.Hom.ext (funext fun _ => rename_trans _ _ _)

/-- Forget to the name type. -/
def names : Format ⥤ Type where
  obj X := X.Name
  map f := TypeCat.ofHom f.names

end Format

/-- An unnamed format pulled back to the name type `Name`. -/
abbrev ofValueFormat (Name : Type) (P : ValueObject.Format) : Format := ⟨Name, ofValuePER Name P⟩

/-- Every injection on names is a morphism of pulled-back formats. -/
def ofValueHom (P : ValueObject.Format) {Name Next : Type} (names : Name ↪ Next) :
    ofValueFormat Name P ⟶ ofValueFormat Next P :=
  ⟨names, fun (s t : NamedObject Name) h => by
    show P.rel (s.rename names).erase (t.rename names).erase
    rw [erase_rename, erase_rename]; exact h⟩

/-- Name-sensitive equality on a name type. -/
abbrev exactFormat (Name : Type) : Format := ⟨Name, exact Name⟩

/-- Equality after erasure on a name type. -/
abbrev erasedFormat (Name : Type) : Format := ofValueFormat Name ValueObject.exact

/-- Equality of links on a name type. -/
abbrev linkedFormat (Name : Type) : Format := ⟨Name, linked Name⟩

/-- Every injection on names is a morphism of exact formats. -/
def exactHom {Name Next : Type} (names : Name ↪ Next) : exactFormat Name ⟶ exactFormat Next :=
  ⟨names, fun _ _ h => congrArg (rename names) h⟩

/-- Every injection on names is a morphism of erased formats. -/
def erasedHom {Name Next : Type} (names : Name ↪ Next) : erasedFormat Name ⟶ erasedFormat Next :=
  ofValueHom ValueObject.exact names

/-- Every injection on names is a morphism of linked formats. -/
def linkedHom {Name Next : Type} (names : Name ↪ Next) : linkedFormat Name ⟶ linkedFormat Next :=
  ⟨names, fun (s t : NamedObject Name) h => by
    show (s.rename names).link = (t.rename names).link
    rw [link_rename, link_rename]; exact congrArg (Link.map names) h⟩

/-- `erase` as a map of formats, from a pulled-back format to the unnamed one. -/
def eraseHom (P : ValueObject.Format) (Name : Type) :
    Format.toPerObj.obj (ofValueFormat Name P) ⟶ (CarrierPER.incl ValueObject).obj P :=
  ⟨erase (Name := Name), fun _ _ h => h⟩

end NamedObject

end Silmaril.Formats.Dasl
