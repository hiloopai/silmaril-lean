module

public import Silmaril.Logic.Lem.Development.Elimination.Thms
public import Silmaril.Logic.Lem.Shallow.Examples

/-! # The primitive instances used by a named client of Function.comb -/

@[expose] public section
namespace Silmaril.Logic.Lem.Development.Examples.Composition
open Core Shallow
open Shallow.Examples (project yes)

abbrev start := Elaboration.World.start {target := .hol} TypeModel.unit

theorem noBatch : installs project.development.files.extension = false := by decide +kernel

def residual : Sentence start.frag :=
  eliminate project.development.files.extension noBatch (assertion yes.claim)

def cond {n : Nat} : Ref start.frag n := ⟨_, start.data _ .cond, fun _ => .bool⟩

/-- Only the Boolean instance of the conditional is prescribed.
The nominal type model and the remaining instances can vary. -/
def imported : Contract start.frag :=
  ⟨{N | N.terms _ (start.data _ .cond) (fun _ => ⟨Bool, false⟩) = (fun (b x y : Bool) => if b then x else y)}, ∅⟩

def env : Signature := linked project.development pinned imported

end Silmaril.Logic.Lem.Development.Examples.Composition
