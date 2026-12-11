module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Thms
public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Read
public import Silmaril.Logic.Lem.Classes.Reconstruction.Whole.Under
public import Silmaril.Logic.Lem.Library.Basic.Installation.Thms
import Silmaril.Proofs.Logic.Lem.Library.Whole.Policy

/-! # Reading a Lem development under its library supplements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Whole
open Reconstruction.Whole Standard.Denotation.Whole
open CrossTarget.Scheduled (SpecPolicy)
open Indreln.Source.Comparison (Setup)

variable {t : Surface.Target} (c : Setup t)

/-- The extra collection specifications cannot publish a name in
Function_extra. This does not require priority at other specifications. -/
theorem preservesDescription {r} {p : Standard.Prepared t} (h : SpecPolicy p r) :
    PreservesDescription p.rules r := Proofs.description h

/-- Allocation inversion and description inversion have separate
premises. Only THE uses the policy on fresh primitive values. -/
def bundle (back : Supplement.PreservesAllocations c.prepared.rules c.rules)
    (desc : PreservesDescription c.prepared.rules c.rules) (fuel := 256) :
    Bundle (some c.rules) c.prepared.types :=
  let base := (Bundle.component c.prepared c.incl fuel c.hooks).withAllocations c.prepared back
  let specs := Bundle.ofInstall (specificationReaderWith c.prepared c.incl desc (fresh_at _))
  let sites := Bundle.ofInstall (Directives.Linker.Whole.LibrarySites.reader _ t c.incl.rules.1.symm c.prepared.machine)
  let values := Bundle.ofInstall (Classes.Reconstruction.Whole.Under.install c.prepared c.incl fuel c.hooks)
  let equality := Bundle.ofInstall (Basic.Installation.reader c.prepared c.incl Development.freshReference)
  let cfg := Bundle.directiveConfig c.prepared c.incl c.hooks
  let aliases := Bundle.ofInstall (Directives.Linker.Whole.builtin cfg).install
  let headers := ((specs.union equality).restrict (· matches .spec ..)).union
    (sites.restrict (· matches .directive ..))
  let bodies := (values.restrict (· matches .value (.plain ..) | .value (.inline ..))).union
    (aliases.restrict (· matches .value (.plain ..)))
  base.union (headers.union bodies)

/-- Per-job reporting and whole-history certification both read the
existing development with the original setup's hooks. -/
def reader (back : Supplement.PreservesAllocations c.prepared.rules c.rules)
    (desc : PreservesDescription c.prepared.rules c.rules) (fuel := 256) :=
  (bundle c back desc fuel).readerWith c.prepared c.incl fuel c.hooks

end Silmaril.Logic.Lem.Library.Whole
