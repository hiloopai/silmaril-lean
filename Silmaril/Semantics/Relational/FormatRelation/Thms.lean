module

public import Silmaril.Semantics.Relational.FormatRelation.Defs

/-! Laws for declarative byte-to-table relations. -/

@[expose] public section

namespace Silmaril.Relational.FormatRelation

universe u v

variable {Table : Type u}

theorem universal_top : (universal : FormatRelation Table) = ⊤ := rfl

theorem le_universal (relation : FormatRelation Table) : relation ≤ universal := le_top

theorem restricted_sup_le (Feature : Type v) (base : FormatRelation Table)
    (used : Silmaril.Formats.Bytes → Table → Set Feature) (left right : Set Feature) :
    restricted base used left ⊔ restricted base used right ≤
      restricted base used (left ∪ right) := by
  intro bytes table valid
  rcases valid with valid | valid
  · exact ⟨valid.1, Set.Subset.trans valid.2 Set.subset_union_left⟩
  · exact ⟨valid.1, Set.Subset.trans valid.2 Set.subset_union_right⟩

theorem restricted_iSup_le {ι : Sort*} (Feature : Type v) (base : FormatRelation Table)
    (used : Silmaril.Formats.Bytes → Table → Set Feature)
    (allowed : ι → Set Feature) :
    (⨆ i, restricted base used (allowed i)) ≤
      restricted base used (⋃ i, allowed i) := by
  intro bytes table valid
  simp only [iSup_apply, iSup_Prop_eq] at valid
  obtain ⟨index, valid⟩ := valid
  exact ⟨valid.1, Set.Subset.trans valid.2 (Set.subset_iUnion allowed index)⟩

inductive MixedFeature where
  | int32
  | utf8
  | gzip
  deriving DecidableEq

def mixedInt32 : Set MixedFeature := {MixedFeature.int32}

def mixedUtf8Gzip : Set MixedFeature := {MixedFeature.utf8, MixedFeature.gzip}

theorem mixed_profile_join (base : FormatRelation Table)
    (used : Silmaril.Formats.Bytes → Table → Set MixedFeature) :
    restricted base used mixedInt32 ⊔ restricted base used mixedUtf8Gzip ≤
      restricted base used (mixedInt32 ∪ mixedUtf8Gzip) :=
  restricted_sup_le MixedFeature base used mixedInt32 mixedUtf8Gzip

theorem mixed_profile_join_strict :
    ¬ (restricted (universal : FormatRelation PUnit)
      (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature))
      (mixedInt32 ∪ mixedUtf8Gzip) ≤
      restricted (universal : FormatRelation PUnit)
        (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature))
        mixedInt32 ⊔
      restricted (universal : FormatRelation PUnit)
        (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature))
        mixedUtf8Gzip) := by
  intro reverse
  have accepted :
      (restricted (universal : FormatRelation PUnit)
        (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature))
        (mixedInt32 ∪ mixedUtf8Gzip)) Silmaril.Formats.Bytes.empty PUnit.unit := by
    exact ⟨trivial, fun feature hfeature => by
      simp [mixedInt32, mixedUtf8Gzip] at hfeature ⊢
      aesop⟩
  have acceptedLower := reverse Silmaril.Formats.Bytes.empty PUnit.unit accepted
  have requiredUtf8 : MixedFeature.utf8 ∈
      ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature) := by simp
  have requiredInt32 : MixedFeature.int32 ∈
      ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature) := by simp
  have rejectedUtf8 : MixedFeature.utf8 ∉ mixedInt32 := by simp [mixedInt32]
  have rejectedInt32 : MixedFeature.int32 ∉ mixedUtf8Gzip := by simp [mixedUtf8Gzip]
  have fromJoin :
      (restricted (universal : FormatRelation PUnit)
        (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature)) mixedInt32)
        Silmaril.Formats.Bytes.empty PUnit.unit ∨
      (restricted (universal : FormatRelation PUnit)
        (fun _ _ => ({MixedFeature.int32, MixedFeature.utf8} : Set MixedFeature)) mixedUtf8Gzip)
        Silmaril.Formats.Bytes.empty PUnit.unit := by
    simpa [FormatRelation.sup_apply] using acceptedLower
  rcases fromJoin with left | right
  · exact rejectedUtf8 (left.2 requiredUtf8)
  · exact rejectedInt32 (right.2 requiredInt32)

theorem restricted_inf (Feature : Type v) (base : FormatRelation Table)
    (used : Silmaril.Formats.Bytes → Table → Set Feature) (left right : Set Feature) :
    restricted base used left ⊓ restricted base used right =
      restricted base used (left ∩ right) := by
  apply le_antisymm
  · intro bytes table valid
    exact ⟨valid.1.1, fun feature hfeature => ⟨valid.1.2 hfeature, valid.2.2 hfeature⟩⟩
  · intro bytes table valid
    exact ⟨⟨valid.1, fun feature hfeature => (valid.2 hfeature).1⟩,
      ⟨valid.1, fun feature hfeature => (valid.2 hfeature).2⟩⟩

namespace Fiber

def Hom (T : Type u) (left right : FormatRelation T) :=
  {m : FormatObject.Hom ⟨T, left⟩ ⟨T, right⟩ // m.toFun = id}

theorem toLe {T : Type u} {left right : FormatRelation T} (m : Hom T left right) : left ≤ right := by
  intro bytes table valid
  have preserved := m.val.preserves bytes table valid
  simpa [m.property] using preserved

def ofLe {T : Type u} {left right : FormatRelation T} (h : left ≤ right) : Hom T left right :=
  ⟨⟨id, fun bytes table valid => h bytes table valid⟩, rfl⟩

theorem hom_ext {T : Type u} {left right : FormatRelation T} (f g : Hom T left right) : f = g := by
  apply Subtype.ext
  apply FormatObject.Hom.ext
  exact f.property.trans g.property.symm

def homEquiv {T : Type u} (left right : FormatRelation T) : Hom T left right ≃ left ≤ right where
  toFun := toLe
  invFun := ofLe
  left_inv := fun _m => hom_ext _ _
  right_inv _ := Subsingleton.elim _ _

theorem hom_iff_le {T : Type u} {left right : FormatRelation T} :
    Nonempty (Hom T left right) ↔ left ≤ right := by
  exact ⟨fun ⟨m⟩ => toLe m, fun h => ⟨ofLe h⟩⟩

end Fiber

/-! A narrow carrier can omit date values while remaining a genuine object of
the same category. The sum-based example below is the recommended embedding.
The older nullable-date example is retained as a separate semantics. -/

namespace DateFreeExample

structure NarrowTable where
  rows : List (Option Int32 × Option String)

structure RichTable where
  rows : List (Option Int32 × Option String × Option Int32)

def embed (table : NarrowTable) : RichTable :=
  ⟨table.rows.map fun row => (row.1, row.2, none)⟩

def project (table : RichTable) : NarrowTable :=
  ⟨table.rows.map fun row => (row.1, row.2.1)⟩

variable (rich : FormatRelation RichTable)

def noDates : FormatRelation RichTable :=
  fun _ table => ∀ row ∈ table.rows, row.2.2 = none

def narrow : FormatRelation NarrowTable := pullback embed rich

def narrowWithPolicy : FormatRelation NarrowTable :=
  pullback embed (rich ⊓ noDates)

def embedding : FormatObject.Hom ⟨NarrowTable, narrow rich⟩ ⟨RichTable, rich⟩ :=
  ⟨embed, fun _bytes _table valid => valid⟩

theorem embedding_preserves {_bytes : Silmaril.Formats.Bytes} {_table : NarrowTable}
    (valid : narrow rich _bytes _table) : rich _bytes (embed _table) := valid

def projectedImage : FormatRelation NarrowTable := image project rich

def projectionArrow : FormatObject.Hom ⟨RichTable, rich⟩
    ⟨NarrowTable, projectedImage rich⟩ :=
  imageHom project rich

theorem projectedImage_witness {bytes : Silmaril.Formats.Bytes} {table : RichTable}
    (valid : rich bytes table) : projectedImage rich bytes (project table) :=
  ⟨table, rfl, valid⟩

end DateFreeExample

namespace DateFreeSumExample

inductive Cell where
  | int32 (value : Int32)
  | text (value : String)

structure NarrowTable where
  rows : List (Option Cell)

structure RichTable where
  rows : List (Option Cell ⊕ Option Int32)

def embed (table : NarrowTable) : RichTable :=
  ⟨table.rows.map fun cell => .inl cell⟩

def project : RichTable → NarrowTable
  | ⟨rows⟩ => ⟨rows.map fun cell => cell.elim id (fun _ => none)⟩

theorem project_embed (table : NarrowTable) : project (embed table) = table := by
  cases table
  simp [embed, project]

variable (rich : FormatRelation RichTable)

def narrow : FormatRelation NarrowTable := pullback embed rich

def embedding : FormatObject.Hom ⟨NarrowTable, narrow rich⟩ ⟨RichTable, rich⟩ :=
  ⟨embed, fun _bytes _table valid => valid⟩

def projectedImage : FormatRelation NarrowTable := image project rich

end DateFreeSumExample

end Silmaril.Relational.FormatRelation
