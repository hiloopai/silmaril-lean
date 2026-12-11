module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Schema

/-! # An opt-in interpretation of indexed positive function fields -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header} {P : Profiles} {o : P.Owner}

/-- Store the original external argument independently of the recipe. -/
def store : (P : Profiles) → (o : P.Owner) → (d : (P.localHeader H o).Atom) →
    {v : H.Atom × External H P o // external v.1 v.2 = d}
  | .common, _, d => ⟨(d, ()), rfl⟩
  | .named _, _, d => ⟨(⟨.bool, trivial⟩, d), rfl⟩

/-- A power and a pair have the same recipe but different codes.
Each edge retains its complete width and type substitution. -/
def classifyAt (P : Profiles) (H : Header) (o : P.Owner)
    (t : Template (P.localHeader H o).params (P.localHeader H o).lengths) :
    Option (TypedSlot (described P) H o t) :=
  if h : t.Uses H.old then
    let d := store P o (H := H) ⟨t, h⟩
    some ⟨⟨_, .atom d.val.1, d.val.2⟩, fun ν => congrArg (fun x => x.val.erase ν) d.property⟩
  else match t with
  | .arr a b =>
    if h : Template.Uses H.old a then do
      let ⟨y, hy⟩ ← classifyAt P H o b
      let d := store P o (H := H) ⟨a, h⟩
      return ⟨⟨_, .power d.val.1 y.2.1, d.val.2, y.2.2⟩,
        fun ν => congrArg₂ Ty.arr (congrArg (fun x => x.val.erase ν) d.property) (hy ν)⟩
    else none
  | .prod a b => do
    let ⟨x, hx⟩ ← classifyAt P H o a
    let ⟨y, hy⟩ ← classifyAt P H o b
    return ⟨⟨_, .prod x.2.1 y.2.1, x.2.2, y.2.2⟩, fun ν => congrArg₂ Ty.prod (hx ν) (hy ν)⟩
  | .list a => do
    let ⟨x, hx⟩ ← classifyAt P H o a
    return ⟨⟨_, .list x.2.1, x.2.2⟩, fun ν => congrArg Ty.list (hx ν)⟩
  | t => do
    let owner ← (List.finRange H.names.length).head?
    let ⟨⟨_, .child i ws ts⟩, eq⟩ ← Indexed.classify (P.head H) ((P.localHeader H o).head owner) t | none
    return ⟨⟨_, .member i, .child i ws ts⟩, fun ν => congrArg (Numeric.Ty.erase ν) eq⟩

def classify (H : Header) := classifyAt .common H ()

instance : Reader (described P) := ⟨classifyAt P⟩

/-- Symbolic templates retain the complete substitution at every child. -/
theorem schema_ext {s t : Schema (described P)} (l : s.layout = t.layout)
    (e : templates s.labels = templates t.labels) : s = t :=
  Proofs.schema_eq l e

instance : DecidableEq (Schema (described P)) := fun s t =>
  letI : DecidableEq Adapter.Schema := Adapter.Schema.layoutEq
  decidable_of_iff (s.layout = t.layout ∧ templates s.labels = templates t.labels)
    ⟨fun h => schema_ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

def elaborate := elaborateWith indexed

/-- Qualified names keep equal spellings in separate modules distinct. -/
def arities (path : Elaboration.Key) (ds : List Surface.TypeDef) : List (Elaboration.Key × (Nat × Nat)) :=
  (Source.inductives ds).map fun d =>
    let p := Source.profile d.params
    (path ++ [d.name.val], p.types.length, p.lengths.length)

def prepare {path E ds} (b : Batch path E ds (described P)) (D : TypeModel) : Prepared (described P) :=
  ⟨E, b.schema, install b.schema.labels D b.checked, realizesAt b.schema.labels D b.checked b.fresh, [], rfl⟩

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
