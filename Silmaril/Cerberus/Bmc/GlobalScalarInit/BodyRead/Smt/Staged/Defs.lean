module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Defs
public import Silmaril.Cerberus.Bmc.CatSmt.Staged.Ordinary.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged

open Silmaril.Logic.Smt

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Core.Dynamics.Env}
  {p : Prepared file conversion fn o ambient} {thread : Nat}

def gate (g : Profile p thread) : WitnessSmt.Fixed (Rows p thread) := ScalarRfSmt.gateFixed (sites p thread) g.fixed

/-- Preserve the original witness ranges, base constraints and scalar RF
terms. Only the ordinary CAT block is replaced. -/
def localAssertions (g : Profile p thread) : List Term :=
  WitnessSmt.ranges (Rows p thread) ++ WitnessSmt.baseTerms (gate g) ++
    ScalarRfSmt.rfAssertions (sites p thread) g.fixed (inputs p thread g.fixed.active)

abbrev Compiled (g : Profile p thread) := CatSmt.Staged.Ordinary.Compiled Cat.RC11.program
  (declarations (Rows p thread)) (WitnessSmt.catInputs (gate g))

/-- The fixed prefix is independent of names or strings in the Core file.
New names have the form `cat_<instruction>_<stage>_<row>_<column>`. -/
def compile (g : Profile p thread) : Except CatSmt.Staged.Ordinary.Error (Compiled g) :=
  CatSmt.Staged.Ordinary.compile Cat.RC11.program (declarations (Rows p thread))
    (WitnessSmt.catInputs (gate g)) (CatSmt.Staged.Ordinary.numbered "cat")

/-- Assemble an in-memory script; this interface does not emit SMT-LIB bytes. -/
def script (g : Profile p thread) (c : Compiled g) : Script :=
  CatSmt.script c.trace.final.decls (localAssertions g ++ (c.trace.final.definitions ++ c.trace.checks))

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged
