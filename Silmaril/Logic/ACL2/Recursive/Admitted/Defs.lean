module

public import Silmaril.Logic.ACL2.Recursive.Institution.Defs
public import Silmaril.Logic.ACL2.Recursive.Certificate
public import Silmaril.Logic.ACL2.OrdinalAdmission.Defs

@[expose] public section

/-!
A recursive block admitted into a world in one checked world-extension step.

`Block.extendWorld` adds every member of a block to a world in a single `World.Extension`, but
accepts any block: it carries no admission evidence. `AdmittedBlock` pairs a block with the existing
admission evidence:
- theorem-name freshness for every member (`TheoremNamesFresh`); function-name freshness is part of
  `Block` (`Block.fresh`);
- a measure argument and block certificate accepted for every member (`BlockCertificate.Accepted`).

Its world is that single extension, so the members are declared together: if any member's body is
rejected, there is no `AdmittedBlock`, and no world from it. The bare `Block.extendWorld` stays
ungated.

This is not an `Event` constructor: `Event` and `Book` are unchanged. An admitted block composes with
a following checked book through `World.Extension.comp`, as `Recursive/Institution` does for bare
blocks.

Limits: the termination and model results need a `CdrSize` for the carrier, since certificates
check CDR decreases only. Worlds have no guard table. A block over `W.signature` must be built for
that world; `Recursive/Transport` (`Block.mapOld`) moves a block to a larger signature.
-/

namespace Silmaril.Logic.ACL2.Recursive

/-- A block whose certificate is accepted for every member, with fresh theorem names. -/
structure AdmittedBlock (W : World) where
  block : Block W.signature
  fresh : block.TheoremNamesFresh W
  argument : MeasureArgument block.members
  certificate : BlockCertificate block
  accepted : certificate.Accepted block argument

namespace AdmittedBlock

variable {W : World}

/-- The world with every member of the block defined. -/
def world (a : AdmittedBlock W) : World := a.block.extendWorld W a.fresh

def extension (a : AdmittedBlock W) : W.Extension a.world := a.block.worldExtension W a.fresh

/-- The ordinal measure of the accepted certificate: the CDR size of the measured argument. -/
def ordinalMeasure (a : AdmittedBlock W) {M : Model W.signature} (size : CdrSize M.primitives) :
    OrdinalAdmission.Measure a.block M :=
  fun state => .natural (size.rank a.argument state)

end AdmittedBlock

end Silmaril.Logic.ACL2.Recursive
