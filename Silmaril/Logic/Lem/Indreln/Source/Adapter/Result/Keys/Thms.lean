module

public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Keys.Defs
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter.Result.Keys

/-! # Lowering the source grouping preserves the full mode carrier -/

public section
namespace Silmaril.Logic.Lem.Indreln.Source.Adapter
open Core Generation

/-- Holds at every arity, including zero inputs or outputs. Lower each
field separately so that products inside a single field stay intact. -/
theorem modeShape_lower {n d} (m : Mode d) (ts : Ctx n d) (wit : Ty n) :
    TupleShape.lower (modeShape m ts wit) =
      modeCarrier m (fun i => TupleShape.lower (ts i)) (TupleShape.lower wit) :=
  Proofs.modeShape_lower m ts wit

theorem modeShape_item {E w s rs rules} (b : Linked E w s rs rules) (i : Fin rs.length) (j : Functions rs i)
    (ts : (k : Fin (b.sig i).arity) → TupleShape.Key ((b.sig i).types k))
    (wit : TupleShape.Key (witnessTy b i)) :
    TupleShape.lower (modeShape (b.mode i j) (fun k => (ts k).val) wit.val) = (Item.fn (b := b) i j).type := by
  rw [modeShape_lower, wit.property.2, funext (fun k => (ts k).property.2), modeCarrier_eq]

end Silmaril.Logic.Lem.Indreln.Source.Adapter
