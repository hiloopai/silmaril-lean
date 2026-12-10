module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Thms
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback

/-! # Native references in an elaborated HOL4 term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted

open Core HOL4.FromLem

variable {O : HOL4.TypeOps} {p : Mapping.Plan} {w : Elaboration.World}
  {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}

/-- Use precisely the kernel identities of the mixed translation. -/
def mixedName {s : Scheme} (c : Basic.Lowering.Target p w B S s) : Elaboration.Key :=
  [c.name.thy, c.name.name]

def mixedTable (rs : List (Ref (Basic.Lowering.fragment p w B S) 0)) :
    ImportsTable (Basic.Lowering.fragment p w B S) :=
  ⟨fun r => mixedName r.sym, rs⟩

/-- A caller may resolve instances with the HOL4 assertion reader and
use that same table for definitions and claims. -/
theorem imports_eq_mixedTable (ids : w.Identities) (rs : List (Ref w.frag 0)) :
    Basic.Lowering.imports p B S ids rs = mixedTable (Basic.Lowering.imports p B S ids rs).instances := rfl

variable {reg fs} {b : Elaboration.Build .hol reg w fs} {a : Ty 0}
  {s : Subject b a} {retain : Selection} {xs : Fields} {expand : Bool}
  {rs : List (Ref (Basic.Lowering.fragment p b.world B S) 0)}

def Checked.mixed (c : Checked s retain (mixedTable rs) (Basic.Lowering.forget p b.world B S) xs expand) :
    Basic.Lowering.Annotated p B S (c.term.map (Basic.Lowering.forget p b.world B S)) :=
  ⟨c.term, rfl⟩

/-- The type substitution is shared by the LHS and the certified body.
The header is the route's actual theory and constant. -/
def Checked.mixedEquation {k sig} {v : Shallow.Value b k sig} {job} {args : Fin sig.arity → Ty 0}
    (u : Mapping.Visible p b.world B S sig)
    (rhs : Checked (.specialize v job args) retain (mixedTable rs) (Basic.Lowering.forget p b.world B S)
      (["hol", "def", u.route.target.thy, u.route.target.name] ++ xs) expand) : HOL4.Sentence S :=
  ((Mapping.link p b.world B S).globals [] ⟨sig, u, args⟩).eq (Basic.Lowering.closed rhs.mixed)

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
