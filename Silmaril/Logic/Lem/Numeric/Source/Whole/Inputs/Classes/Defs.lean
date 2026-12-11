module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Inputs.Standard
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Clients
public import Silmaril.Logic.Lem.Classes.Reconstruction.Declarations.Admission

/-! # The numeric and class installation laws on one set of source trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole.WithClasses
open Reconstruction.Whole (Contract InstallReaderAt ReaderAt)
open Classes.Reconstruction.Declarations (classContract classLaw classMeaning classReader)
variable {t : Surface.Target} (a : Standard.Prepared t)

abbrev contract : Contract := Contract.union (Whole.contract t a.types) (classContract a.classes)
abbrev law : Contract.Law (contract a) :=
  Contract.Law.union (Matches t a.types) (classLaw a.classes)
abbrev interpretation : Standard.Denotation.Whole.Meaning (contract a) :=
  Standard.Denotation.Whole.Meaning.union (meaning t a.types) (classMeaning a.classes)

/-- Keep the original numeric, class, instance and qualified value
certificates. Ordinary jobs use the mixed expression reader. -/
def reader (fuel := 512) : ReaderAt (Clients.alignment a (law a)) (some a.rules) a.types :=
  Clients.reader a (InstallReaderAt.union ((Whole.reader a).atTypes a.types).install (classReader a fuel)) fuel

end Silmaril.Logic.Lem.Numeric.Source.Whole.WithClasses
