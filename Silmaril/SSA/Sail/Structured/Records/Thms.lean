module

public import Silmaril.SSA.Sail.Structured.Records.Defs
import Silmaril.Proofs.SSA.Sail.Structured.Records.Correctness

/-! # Nominal field resolution, immutable replacement and primitive embedding -/

public section

namespace Silmaril.Sail.Structured.Records

theorem Layout.make?_isSome_iff (name : String) (labels : List String) :
    (Layout.make? name labels).isSome = true ↔ labels.Nodup := by
  simp [Layout.make?]

theorem Layout.find?_eq_some_iff (l : Layout) (label : String) (f : Field l) :
    l.find? label = some f ↔ label = f.label := by
  cases f with
  | mk key mem => by_cases h : label = key <;> simp [Layout.find?, h, mem]

theorem Layout.find?_eq_none_iff (l : Layout) (label : String) :
    l.find? label = none ↔ label ∉ l.labels := by
  simp [Layout.find?]

/-- Full initializers have exactly the declared names, each once. -/
theorem Layout.checkLabels_iff (l : Layout) (labels : List String) :
    l.checkLabels labels = true ↔
      labels.Nodup ∧ ∀ key, key ∈ labels ↔ key ∈ l.labels :=
  Proofs.Sail.Structured.Records.checkLabels_iff l labels

variable {K : Type} {s : Schema K} {V : K → Type}

theorem GeneralSchema.asCode_ne {a b : GeneralSchema K} (h : a.layout.name ≠ b.layout.name) :
    a.asCode ≠ b.asCode :=
  fun e => h (congrArg Layout.name (Code.record.inj e).1)

/-- The executable update is the unique record satisfying the field laws. -/
theorem Record.replaces_iff (r r' : Record s V) (f : Field s.layout) (v : V (s.code f)) :
    r.Replaces f v r' ↔ r' = r.set f v :=
  Proofs.Sail.Structured.Records.replaces_iff r r' f v

@[simp] theorem Record.get_set (r : Record s V) (f : Field s.layout) (v : V (s.code f)) :
    (r.set f v).get f = v :=
  ((r.replaces_iff _ f v).mpr rfl).1

theorem Record.get_set_other (r : Record s V) (f g : Field s.layout)
    (v : V (s.code f)) (h : g ≠ f) :
    (r.set f v).get g = r.get g :=
  ((r.replaces_iff _ f v).mpr rfl).2 g h

variable {q : GeneralSchema K} {p : PrimitiveSchema K}

/-- Every embedded primitive field is a leaf, even if the scalar family
and a record happen to use the same runtime representation. -/
theorem PrimitiveSchema.embed_field_ne_record (p : PrimitiveSchema K)
    (f : Field p.layout) (q : GeneralSchema K) :
    p.embed.code f ≠ q.asCode := by
  intro h
  cases h

@[simp] theorem Record.unpack_pack (r : Record q (Value V)) : r.pack.unpack = r := rfl

@[simp] theorem Value.pack_unpack (v : Value V q.asCode) : v.unpack.pack = v := by
  cases v
  rfl

/-- Embedding wraps the selected value at its scalar code. -/
@[simp] theorem Record.embed_get (r : Record p V) (f : Field p.layout) :
    r.embed.get f = .scalar (r.get f) := rfl

theorem Record.embed_injective : Function.Injective (Record.embed (s := p) (V := V)) := by
  intro a b h
  exact congrArg Record.mk (funext fun f => Value.scalar.inj (congrArg (fun r => r.get f) h))

theorem Record.embed_set (r : Record p V) (f : Field p.layout) (v : V (p.code f)) :
    (r.set f v).embed = r.embed.set f (.scalar v) :=
  Proofs.Sail.Structured.Records.embed_set r f v

end Silmaril.Sail.Structured.Records
