module

public import Silmaril.Logic.Lem.Datatype.Nested.Mutual.Model
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
import Silmaril.Proofs.Logic.Lem.Datatype.Nested.Mutual.Schema

/-! # Scoped formation for genuinely nested simultaneous variants -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Nested.Mutual
open Core Positive.Branching
open Elaboration (Check reject Key)
variable {H : Header} {G : Group H}

instance shapeEq : DecidableEq (Shape H)
  | .var k, .var l => decidable_of_iff (k = l) ⟨congrArg _, Shape.var.inj⟩
  | .var _, .app .. | .app .., .var _ => isFalse (by intro h; cases h)
  | .app i xs, .app j ys =>
    letI (k : Fin H.params) : Decidable (xs k = ys k) := shapeEq (xs k) (ys k)
    decidable_of_iff (i = j ∧ ∀ k, xs k = ys k)
      ⟨fun h => congrArg₂ Shape.app h.1 (funext h.2), fun h => ⟨(Shape.app.inj h).1, congrFun (Shape.app.inj h).2⟩⟩

def shapes (s : Schema nested) : List (List (List (Shape s.header))) :=
  List.ofFn fun i => List.ofFn fun c => List.ofFn (slot s.labels i c)

/-- Compare all substitutions independently of the functions in the layout. -/
theorem schema_ext {s t : Schema nested} (layout : s.layout = t.layout)
    (eq : HEq (shapes s) (shapes t)) : s = t := Proofs.schema_eq layout eq

instance : DecidableEq (Schema nested) := fun s t =>
  letI : DecidableEq Adapter.Schema := Adapter.Schema.layoutEq
  if h : s.layout = t.layout then
    let e : List (List (List (Shape s.header))) = List (List (List (Shape t.header))) :=
      congrArg (fun l : Adapter.Schema => List (List (List (Shape l.header)))) h
    decidable_of_iff (cast e (shapes s) = shapes t)
      ⟨fun eq => schema_ext h ((cast_heq _ _).symm.trans (heq_of_eq eq)), fun eq => by cases eq; rfl⟩
  else isFalse (fun eq => h (congrArg Schema.layout eq))

def shape? (H : Header) : Template H.params H.lengths → Option (Shape H)
  | .param k => some (.var k)
  | .named c _ xs => do
    let i ← (List.finRange H.names.length).find? (fun i => H.head i = c)
    if h : H.params = c.arity then
      let ys := Group.tabulate fun k => shape? H (xs (Fin.cast h k))
      if ok : ∀ k, (ys k).isSome then
        some (.app i (Core.unaryArgs fun k => (ys k).get (ok k)))
      else none
    else none
  | _ => none

theorem unsized {l} (u : l = 0) (ν : Sizes l) : ν = Adapter.anchor := by
  subst l; funext j; exact j.elim0

/-- Recheck the complete expanded type. The correctness of the
proposal and injectivity of a source abbreviation are unnecessary. -/
def classify (H : Header) (t : Template H.params H.lengths) : Option (Classified H t nested) := do
  let e ← shape? H t
  if ok : H.lengths = 0 ∧ e.type Adapter.anchor = t.erase Adapter.anchor then
    return ⟨⟨e.recipe, e, rfl⟩, fun ν => by rw [unsized ok.1 ν]; exact ok.2⟩
  else none

instance : Reader nested := ⟨fun H _ => classify H⟩

def Shape.variable? (e : Shape H) : Option {k // e = .var k} :=
  match e with
  | .var k => some ⟨k, rfl⟩
  | .app .. => none

def base? (L : Labels G nested) (i : H.Index) : Option (Base L i) :=
  (List.finRange (G.body i).count).findSome? fun c =>
    let ks := Group.tabulate fun j => (slot L i c j).variable?
    if ok : ∀ j, (ks j).isSome then
      some ⟨c, fun j => ((ks j).get (ok j)).val, fun j => ((ks j).get (ok j)).property⟩
    else none

def Shape.nests : Shape H → Bool
  | .var _ => false
  | .app _ xs => decide (∃ k, (xs k).variable?.isNone)

structure Formation (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) where
  batch : Batch path E ds nested
  mutualGroup : 1 < batch.schema.header.names.length
  nestedSlot : ∃ i c j, (slot batch.schema.labels i c j).nests
  base : ∀ i, Base batch.schema.labels i

def elaborate (path : Key) (E : Source.Env) (ds : List Surface.TypeDef) : Check (Formation path E ds) := do
  let b ← elaborateWith nested path E ds
  let L := b.schema.labels
  if h : 1 < b.schema.header.names.length ∧ ∃ i c j, (slot L i c j).nests then
    let base := Group.tabulate (base? L)
    if ok : ∀ i, (base i).isSome then return ⟨b, h.1, h.2, fun i => (base i).get (ok i)⟩
    else reject default "expected a parameter-only base for each nested member"
  else reject default "expected a nested application in a simultaneous group"

def prepare {path E ds} (b : Formation path E ds) (D : TypeModel) : Prepared nested :=
  ⟨E, b.batch.schema, install D b.base, realizes D b.base b.batch.checked, [], rfl⟩

end Silmaril.Logic.Lem.Datatype.Nested.Mutual
