module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Standard.Ordered
public import Silmaril.Logic.Lem.Reconstruction.Whole.Supplement.Thms
public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Supplied.Defs
public import Silmaril.Logic.Lem.Library.Basic.Installation.Thms

/-! # Reading a Lem development under its library supplements -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Whole
open Elaboration Reconstruction.Whole Standard.Denotation.Whole
open CrossTarget.Scheduled (SpecPolicy)
open Indreln.Source.Comparison (Setup)

variable {t : Surface.Target} {r : Rules}

/-- A specification may be authorized by Standard or by a collection
supply. The latter cannot override the description primitive. -/
theorem preservesDescription {p : Standard.Prepared t} (h : SpecPolicy p r) :
    PreservesDescription p.rules r :=
  fun w s l x ty v path issued => (h issued).elim id fun ⟨lib, _, coll⟩ =>
    PreservesDescription.collections lib p.rules w s l x ty v path (.inl (.inl coll))

/-- Keep the same component and hooks as the build. Backward inclusion
is needed at allocations and, independently, at THE. -/
def bundleWith (p : Standard.Prepared t) (inc : Component p.rules r p.types) (hooks : Hooks (some r) p.types)
    (back : Supplement.PreservesAllocations p.rules r) (desc : PreservesDescription p.rules r) (fuel := 256) :
    Bundle (some r) p.types :=
  let base := (Bundle.component p inc fuel hooks).withAllocations p back
  let specs := Bundle.ofInstall (specificationReaderWith p inc desc (fresh_at _))
  let eq := Bundle.ofInstall (Basic.Installation.reader p inc Development.freshReference)
  let classes := Bundle.ofInstall (Classes.Reconstruction.Declarations.installReaderWith p inc (hooks := hooks))
  let aliases := Bundle.ofInstall (Directives.Linker.Whole.builtin (Bundle.directiveConfig p inc hooks)).install
  let extra := ((specs.union eq).restrict (· matches .spec ..)).union
    (classes.restrict (· matches .classDef .. | .instanceDef ..))
  base.union (extra.union (aliases.restrict (· matches .value (.plain ..))))

variable (c : Setup t)

def bundle (back : Supplement.PreservesAllocations c.prepared.rules c.rules)
    (desc : PreservesDescription c.prepared.rules c.rules) (fuel := 256) :
    Bundle (some c.rules) c.prepared.types :=
  bundleWith c.prepared c.incl c.hooks back desc fuel

/-- Per-job reporting and whole-history certification both read the
existing development with the original setup's hooks. -/
def reader (back : Supplement.PreservesAllocations c.prepared.rules c.rules)
    (desc : PreservesDescription c.prepared.rules c.rules) (fuel := 256) :=
  (bundle c back desc fuel).readerWith c.prepared c.incl fuel c.hooks

end Silmaril.Logic.Lem.Library.Whole
