module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded

/-! # Standard expressions beside nominal installations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
open Elaboration Reconstruction.Expression.Read.Combined Standard.Denotation.Whole
variable {t : Surface.Target} (a : Standard.Prepared t)

abbrev combinedAlignment := Guarded.alignment a (alignment a.groups t).install

/-- Use the full lexical policy for other jobs and the same chosen
operands for datatype and nominal installations. -/
def combined (want : Elaboration.Key → Bool := fun _ => true) (fuel := 256) :
    Reconstruction.Whole.ReaderAt
      (withInputLaw (combinedAlignment a) (batchMeaning a.groups t) Development.pinned)
      (some ((Written.rules a.groups t want).union a.rules rfl)) a.types :=
  Guarded.readerWith a (Component.right (a := Written.rules a.groups t want) (b := a.rules) rfl)
    ((pinnedReader a want).atTypes a.types).install fuel (Written.adapterFor a want).hooks

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs
