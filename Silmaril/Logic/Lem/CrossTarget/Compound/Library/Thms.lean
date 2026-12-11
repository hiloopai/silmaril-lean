module

public import Silmaril.Logic.Lem.CrossTarget.Compound.Library.Defs
import Silmaril.Proofs.Logic.Lem.CrossTarget.Compound.Library

/-! # Exact availability of paired library operations in the named checker -/

public section
namespace Silmaril.Logic.Lem.CrossTarget.Compound
open Elaboration

variable {ss tt : Sources} {m : Bool}

/-- Both catalogue installations guarantee successful construction. -/
theorem number?_iff (h : Standard.Linked .hol ss) (i : Standard.Linked .isabelle tt)
    (types : h.prepared.types = i.prepared.types)
    (on : h.prepared.reals?.isSome = i.prepared.reals?.isSome)
    (k : Key) : (number? h i types on k).isSome ↔ Library.Numbers.Agreement.admitted h i k :=
  Proofs.number?_iff h i types on k

/-- This excludes opposite precedence for map union and unspecified ordering. -/
theorem collection?_iff (d : Linked ss m) (run : linkSources ss m (profile := Standard.mathematical) = .ok d)
    (layouts : d.hol.prepared.layouts = d.isa.prepared.layouts) (o : Library.Collections.Op) :
    (collection? d run layouts o).isSome ↔ d.uniformCollection o :=
  Proofs.collection?_iff d run layouts o

end Silmaril.Logic.Lem.CrossTarget.Compound
