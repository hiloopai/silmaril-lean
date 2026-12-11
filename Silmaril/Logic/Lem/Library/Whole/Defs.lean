module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Defs
public import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
public import Silmaril.Logic.Lem.Library.Boolean.Installation.Thms
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Specification

/-! # Reading an existing Lem development under its library supplements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Whole
open Reconstruction.Whole Reconstruction.Expression.Read.Combined
open Indreln.Source.Comparison (Setup)

variable {t : Surface.Target} (c : Setup t)

/-- The inclusion selects the incoming basis. Each callback checks the
actual installation. Inversion rules needing priority over the other
components must be supplied separately. -/
def bundle (fuel := 256) : Bundle (some c.rules) c.prepared.types :=
  let b := Bundle.ofInstall Boolean.Installation.reader
  let catalogue := Bundle.catalogue c.prepared c.incl
  let cls := c.prepared.classes.trans c.incl
  let specs := (Bundle.ofInstall (Classes.Reconstruction.Whole.Specification.install cls fuel)).restrict
    (· matches .spec ..)
  let values := (Bundle.ofInstall (Classes.Reconstruction.Whole.install cls fuel)).restrict
    (· matches .value (.plain ..) | .value (.inline ..))
  let cfg := Bundle.directiveConfig c.prepared c.incl c.hooks
  let directives := Bundle.directives cfg (Guarded.expressionsWith c.prepared c.incl fuel c.hooks)
  (b.union catalogue).union ((specs.union values).union directives)

/-- Use `report` for per-job diagnostics or `readBuild?` for a certificate.
Both consume the original build and the same guarded expression reader. -/
def reader (fuel := 256) :=
  Guarded.readerWith c.prepared c.incl (bundle c fuel).install fuel c.hooks

end Silmaril.Logic.Lem.Library.Whole
