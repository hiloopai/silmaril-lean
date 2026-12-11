module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Defs
public import Silmaril.Logic.Lem.TupleShape.Defs

/-! # Source types of generated relation functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter
open Core Generation
variable {n d : Nat}

/-- Bundle the given fields once. A single field retains its own
grouping even when its carrier is itself a product. -/
def checkerPayload : List (Ty n) → Ty n
  | [] => unitTy
  | [a] => a
  | args => TupleShape.tuple args

/-- Use the same ordered projection as the generated Core term.
The optional witness is the last field of the output tuple. -/
def modeShape (m : Mode d) (ts : Ctx n d) (wit : Ty n) : Ty n :=
  let fields := List.ofFn (Positions.project m false ts) ++ if m.witness then [wit] else []
  Ty.arrows (Positions.project m true ts) (wrapTy (checkerPayload fields) m.choice)

/-- The carrier can be computed before the linker has built the
full group. It is definitionally the type of the generated item. -/
def modeCarrier (m : Mode d) (ts : Ctx n d) (wit : Ty n) : Ty n :=
  let out := Positions.project m false ts
  let payload := if m.witness then withTail wit out else bundleTy out
  Ty.arrows (Positions.project m true ts) (wrapTy payload m.choice)

theorem modeCarrier_eq {E w s rs rules} (b : Linked E w s rs rules)
    (i : Fin rs.length) (j : Functions rs i) :
    modeCarrier (b.mode i j) (b.sig i).types (witnessTy b i) = (Item.fn (b := b) i j).type := rfl

end Silmaril.Logic.Lem.Indreln.Source.Adapter
