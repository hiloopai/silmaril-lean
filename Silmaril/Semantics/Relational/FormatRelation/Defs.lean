module

public import Silmaril.Formats.Bytes
public import Silmaril.Prelude.Bytes.Defs
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Data.Set.Lattice.Order

/-! Declarative byte-to-table relations.

An object records a table type and a relation from fixed bytes to that type.
Morphisms carry a table map and a proof that the map preserves the relation.
-/

@[expose] public section

namespace Silmaril.Relational

universe u v

open CategoryTheory

abbrev FormatRelation (Table : Type u) := Silmaril.Formats.Bytes → Table → Prop

def kbytesOctets (wire : Silmaril.KBytes) : Silmaril.Formats.Bytes :=
  Silmaril.Formats.Bytes.ofList wire.toList

def kbytesRelation {Table : Type u} (relation : FormatRelation Table) :
    Silmaril.KBytes → Table → Prop :=
  fun wire table => relation (kbytesOctets wire) table

structure FormatObject where
  Table : Type u
  relation : FormatRelation Table

namespace FormatObject

variable {A B C : FormatObject}

structure Hom (A B : FormatObject) where
  toFun : A.Table → B.Table
  preserves : ∀ bytes table, A.relation bytes table → B.relation bytes (toFun table)

@[ext] theorem Hom.ext {f g : Hom A B} (same : f.toFun = g.toFun) : f = g := by
  cases f
  cases g
  cases same
  rfl

def id (A : FormatObject) : Hom A A :=
  ⟨fun table => table, fun _ _ h => h⟩

def comp (f : Hom A B) (g : Hom B C) : Hom A C :=
  ⟨g.toFun ∘ f.toFun, fun bytes table valid => g.preserves bytes (f.toFun table)
    (f.preserves bytes table valid)⟩

instance : CategoryTheory.Category FormatObject where
  Hom := Hom
  id := id
  comp := fun f g => comp f g
  id_comp f := Hom.ext (by funext table; rfl)
  comp_id f := Hom.ext (by funext table; rfl)
  assoc f g h := Hom.ext (by funext table; rfl)

def forgetTable (object : FormatObject) : Type u := object.Table

def forgetHom {A B : FormatObject} (morphism : FormatObject.Hom A B) :
    forgetTable A → forgetTable B := morphism.toFun

def forget : FormatObject ⥤ Type u where
  obj object := object.Table
  map morphism := TypeCat.ofHom morphism.toFun
  map_id _ := by apply TypeCat.Hom.ext; rfl
  map_comp _ _ := by apply TypeCat.Hom.ext; rfl

theorem forgetHom_id (object : FormatObject) :
    forgetHom (FormatObject.id object) = (fun x => x) := rfl

theorem forgetHom_comp {A B C : FormatObject}
    (f : FormatObject.Hom A B) (g : FormatObject.Hom B C) :
    forgetHom (FormatObject.comp f g) = forgetHom g ∘ forgetHom f := rfl

end FormatObject

namespace FormatRelation

variable {Table : Type u}

instance : LE (FormatRelation Table) where
  le left right := ∀ bytes table, left bytes table → right bytes table

instance : PartialOrder (FormatRelation Table) where
  le_refl _ _ _ h := h
  le_trans := fun a b c h₁ h₂ bytes table h => h₂ bytes table (h₁ bytes table h)
  le_antisymm := fun a b h₁ h₂ => by
    funext bytes table
    apply propext
    exact ⟨fun h => h₁ bytes table h, fun h => h₂ bytes table h⟩

instance : CompleteLattice (FormatRelation Table) :=
    inferInstanceAs (CompleteLattice (Silmaril.Formats.Bytes → Table → Prop))

theorem le_iff {left right : FormatRelation Table} : left ≤ right ↔
    ∀ bytes table, left bytes table → right bytes table := Iff.rfl

@[simp] theorem sup_apply (left right : FormatRelation Table)
    (bytes : Silmaril.Formats.Bytes) (table : Table) :
    (left ⊔ right) bytes table ↔ left bytes table ∨ right bytes table := Iff.rfl

@[simp] theorem inf_apply (left right : FormatRelation Table)
    (bytes : Silmaril.Formats.Bytes) (table : Table) :
    (left ⊓ right) bytes table ↔ left bytes table ∧ right bytes table := Iff.rfl

@[simp] theorem iSup_eval {ι : Sort*} (relations : ι → FormatRelation Table)
    (bytes : Silmaril.Formats.Bytes) (table : Table) :
    (⨆ i, relations i) bytes table ↔ ∃ i, relations i bytes table := by
  simp only [iSup_apply, iSup_Prop_eq]

@[simp] theorem iInf_eval {ι : Sort*} (relations : ι → FormatRelation Table)
    (bytes : Silmaril.Formats.Bytes) (table : Table) :
    (⨅ i, relations i) bytes table ↔ ∀ i, relations i bytes table := by
  simp only [iInf_apply, iInf_Prop_eq]

def universal : FormatRelation Table := ⊤

def pullback {T U : Type u} (f : T → U) (relation : FormatRelation U) :
    FormatRelation T := fun bytes table => relation bytes (f table)

def image {T U : Type u} (f : T → U) (relation : FormatRelation T) :
    FormatRelation U := fun bytes table => ∃ source, f source = table ∧ relation bytes source

theorem image_le_iff_pullback_le {T U : Type u} (f : T → U) (left : FormatRelation T)
    (right : FormatRelation U) : image f left ≤ right ↔ left ≤ pullback f right := by
  constructor
  · intro h bytes table valid
    exact h bytes (f table) ⟨table, rfl, valid⟩
  · intro h bytes table valid
    obtain ⟨source, rfl, valid⟩ := valid
    exact h bytes source valid

def imageHom {T U : Type u} (f : T → U) (relation : FormatRelation T) :
    FormatObject.Hom ⟨T, relation⟩ ⟨U, image f relation⟩ :=
  ⟨f, fun _bytes table valid => ⟨table, rfl, valid⟩⟩

def restricted {Feature : Type v} (base : FormatRelation Table)
    (used : Silmaril.Formats.Bytes → Table → Set Feature)
    (allowed : Set Feature) : FormatRelation Table :=
  fun bytes table => base bytes table ∧ used bytes table ⊆ allowed

theorem restricted_mono {Feature : Type v} {base : FormatRelation Table}
    {used : Silmaril.Formats.Bytes → Table → Set Feature} {left right : Set Feature}
    (h : left ⊆ right) : restricted base used left ≤ restricted base used right := by
  intro bytes table valid
  exact ⟨valid.1, valid.2.trans h⟩

def Subrelation (valid : FormatRelation Table) := Set.Iic valid

instance subrelationCompleteLattice (valid : FormatRelation Table) :
    CompleteLattice (Subrelation valid) :=
  @Set.Iic.instCompleteLattice (FormatRelation Table)
    FormatRelation.instCompleteLattice valid

def subrelationMk {valid relation : FormatRelation Table} (below : relation ≤ valid) :
    Subrelation valid := ⟨relation, below⟩

@[simp] theorem subrelationMk_val {valid relation : FormatRelation Table}
    (below : relation ≤ valid) : ((subrelationMk below : Subrelation valid) : FormatRelation Table) = relation := rfl

end FormatRelation

end Silmaril.Relational
