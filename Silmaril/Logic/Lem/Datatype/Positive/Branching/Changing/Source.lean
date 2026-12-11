module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Model
public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Link
import Silmaril.Proofs.Logic.Lem.Datatype.Positive.Branching.Changing.Schema

/-! # An opt-in interpretation of indexed positive function fields -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
open Core
variable {H : Header}

/-- A power and a pair have the same recipe but different codes.
Each edge retains its complete width and type substitution. -/
def classify (H : Header) (t : Template H.params H.lengths) : Option (Classified H t indexed) :=
  if h : t.Uses H.old then some ⟨⟨_, .atom ⟨t, h⟩, ()⟩, fun _ => rfl⟩
  else match t with
  | .arr a b =>
    if h : Template.Uses H.old a then do
      let ⟨y, hy⟩ ← classify H b
      return ⟨⟨_, .power ⟨a, h⟩ y.2.1, (), y.2.2⟩, fun ν => congrArg (Ty.arr (a.erase ν)) (hy ν)⟩
    else none
  | .prod a b => do
    let ⟨x, hx⟩ ← classify H a
    let ⟨y, hy⟩ ← classify H b
    return ⟨⟨_, .prod x.2.1 y.2.1, x.2.2, y.2.2⟩, fun ν => congrArg₂ Ty.prod (hx ν) (hy ν)⟩
  | .list a => do
    let ⟨x, hx⟩ ← classify H a
    return ⟨⟨_, .list x.2.1, x.2.2⟩, fun ν => congrArg Ty.list (hx ν)⟩
  | t => do
    let owner ← (List.finRange H.names.length).head?
    let ⟨⟨_, .child i ws ts⟩, eq⟩ ← Indexed.classify H.head (H.head owner) t | none
    return ⟨⟨_, .member i, .child i ws ts⟩, fun ν => congrArg (Numeric.Ty.erase ν) eq⟩

instance : Reader indexed := ⟨classify⟩

/-- Symbolic templates retain the complete substitution at every child. -/
theorem schema_ext {s t : Schema indexed} (l : s.layout = t.layout)
    (e : templates s.labels = templates t.labels) : s = t :=
  Proofs.schema_eq l e

instance : DecidableEq (Schema indexed) := fun s t =>
  letI : DecidableEq Adapter.Schema := Adapter.Schema.layoutEq
  decidable_of_iff (s.layout = t.layout ∧ templates s.labels = templates t.labels)
    ⟨fun h => schema_ext h.1 h.2, by rintro rfl; exact ⟨rfl, rfl⟩⟩

def elaborate := elaborateWith indexed

def prepare {path E ds} (b : Batch path E ds indexed) (D : TypeModel) : Prepared indexed :=
  ⟨E, b.schema, install b.schema.labels D b.checked, realizes b.schema.labels D b.checked⟩

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing
