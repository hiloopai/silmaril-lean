module

public import Silmaril.Logic.Lem.CrossTarget.Defs
public import Silmaril.Logic.Lem.Library.Collections.Client.Defs

/-! # Collection primitives with a uniform mathematical interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.CrossTarget
open Core Elaboration Library.Collections

variable {ss : Sources} {manual : Bool} (d : Linked ss manual)

/-- Require actual installations on both selections. Map union has opposite
precedence. HOL4 leaves ordered enumeration unspecified. -/
def Linked.uniformCollection (o : Op) : Bool :=
  o != .mapUnion && o != .ordered && (jobs d.hol).any (Client.installs o) && (jobs d.isa).any (Client.installs o)

def Linked.collectionKeys (k : Key) : Prop := ∃ o, d.uniformCollection o ∧ o.slot.key = k

abbrev Linked.collectionFragment := dependencies (world d.hol) (world d.isa) d.collectionKeys

end Silmaril.Logic.Lem.CrossTarget
