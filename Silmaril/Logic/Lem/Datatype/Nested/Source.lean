module

public import Silmaril.Logic.Lem.Datatype.Source.Check
public import Silmaril.Logic.Lem.Datatype.Nested.Operators

/-! # Forming one unary variant after lexical lookup and abbreviation expansion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested
open Core Source
open Elaboration (Key Check reject)

abbrev Variant := List (Surface.Name × List Surface.Ty)
abbrev Ctor (cs : Variant) := Fin cs.length
abbrev Slot (cs : Variant) (c : Ctor cs) := Fin (cs.get c).2.length
abbrev Depths (cs : Variant) := (c : Ctor cs) → Slot cs c → Nat

def layout {cs : Variant} (ds : Depths cs) : Layout :=
  ⟨cs.length, fun c => (cs.get c).2.length, ds⟩

structure Declaration (path : Key) (E : Env) (d : Surface.TypeDef) where
  scope : Env
  declared : DeclaresAll path E [d] scope
  constructors : Variant
  variant : d.body = .variant constructors
  unary : (profile d.params).types.length = 1
  unsized : (profile d.params).lengths.length = 0
  depths : Depths constructors
  base : Ctor constructors
  ground : ∀ j, depths base j = 0

variable {path : Key} {E : Env} {d : Surface.TypeDef}

def Declaration.family (s : Declaration path E d) : Family :=
  ⟨path, d.name.val, layout s.depths, s.base, s.ground⟩

def Declaration.key (s : Declaration path E d) (c : s.family.Tag) : Key :=
  path ++ [(s.constructors.get c).1.val]

/-- Check the whole expanded type at each original slot. No
injectivity or variance property of a source alias is needed. -/
structure Typed (s : Declaration path E d) : Prop where
  head : s.family.head = (profile d.params).head path d.name.val
  fresh : s.family.head ∉ E.heads
  fields (c : Ctor s.constructors) (j : Slot s.constructors c) :
    ∃ t, Forms s.scope (profile d.params) ((s.constructors.get c).2.get j).val (.ty t) ∧
      ∀ ν, (s.unary ▸ t.erase ν) = s.family.args c j

/-- A depth proposal only. The checker compares the recovered type
with the full nominal application before using it. -/
def depth {n : Nat} : Ty n → Nat
  | .named c _ ts => if h : 0 < c.arity then depth (ts ⟨0, h⟩) + 1 else 0
  | _ => 0

theorem unsized_eq {k : Nat} (h : k = 0) (ν : Sizes k) : ν = Adapter.anchor := by
  subst k; exact Subsingleton.elim _ _

abbrev Checked (path : Key) (E : Env) (d : Surface.TypeDef) := {s : Declaration path E d // Typed s}

def check (path : Key) (E : Env) (d : Surface.TypeDef) : Check (Checked path E d) := do
  let p := profile d.params
  let pos := d.name.span
  let ⟨F, decl⟩ ← declareAll path E [d]
  let .isTrue u := (inferInstance : Decidable (p.types.length = 1)) | reject pos "expected one type parameter"
  let .isTrue v := (inferInstance : Decidable (p.lengths.length = 0)) | reject pos "unexpected numeric parameters"
  match e : d.body with
  | .variant cs =>
    let fields ← collect fun (c : Ctor cs) =>
      collect fun (j : Slot cs c) => lowerType F p ((cs.get c).2.get j)
    let ds : Depths cs := fun c j => depth ((fields c j).1.erase Adapter.anchor)
    let some b := (List.finRange cs.length).findSome? (fun c =>
      if h : ∀ j, ds c j = 0 then some (⟨c, h⟩ : {k // ∀ j, ds k j = 0}) else none)
      | reject pos "no constructor with only parameter fields"
    let s : Declaration path E d := ⟨F, decl, cs, e, u, v, ds, b.val, b.property⟩
    let .isTrue hd := (inferInstance : Decidable (s.family.head = p.head path d.name.val))
      | reject pos "different operator profile"
    let .isTrue fr := (inferInstance : Decidable (s.family.head ∉ E.heads)) | reject pos "existing type head"
    let .isTrue eq := (inferInstance : Decidable (∀ c j, (u ▸ (fields c j).1.erase Adapter.anchor) = s.family.args c j))
      | reject pos "expected iterated applications of the declared head to its parameter"
    return ⟨s, hd, fr, fun c j => ⟨(fields c j).1, (fields c j).2, fun ν => by
      rw [unsized_eq v ν]; exact eq c j⟩⟩
  | _ => reject pos "expected a single variant"

end Silmaril.Logic.Lem.Datatype.Nested
