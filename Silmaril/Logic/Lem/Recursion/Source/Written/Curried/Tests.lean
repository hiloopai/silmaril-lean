module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Targets
public import Silmaril.Logic.Lem.Recursion.Iteration.Examples
import Silmaril.Proofs.Logic.Lem.Recursion.Source.Written.Curried.Examples
meta import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Jobs
meta import Silmaril.Logic.Lem.Recursion.Spine.Tests
import Silmaril.Logic.Lem.Recursion.Spine.Tests
import all Silmaril.Logic.Lem.Recursion.Iteration.Examples

/-! # Exact file coverage, a divergent tail loop and ordered list jobs -/

namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
open scoped Shallow
set_option maxRecDepth 16000

public theorem foldl_trees (isa : Bool) : HasTrees isa := Proofs.covered isa

/-- The mathematical profile admits the two-cycle. Its designated
function solves the equation at both states even though neither is in
the least domain. -/
public theorem waitFor (isa x : Bool) :
    observations (Iteration.Examples.project isa) = [([["Toggle", "waitFor"]], true)] ∧
    ¬Iteration.Examples.cycle.Domain x ∧ Iteration.Examples.search isa (fun _ => false) x = false :=
  ⟨by cases isa <;> lem_rfl, Iteration.Examples.diverges x, Iteration.Examples.misses isa x⟩

private def check (t : Surface.Target) (text : String) (names : List String) : Bool :=
  match Lem.Standard.linkSources t [("list.lem", text)] with
  | .error _ => false
  | .ok d => observations d == names.map fun n => ([["List", n]], true)

private def before := "val endValue : list bool -> bool
let rec endValue xs = match xs with
  x :: xs -> if x then endValue xs else false
  | [] -> true end"

private def rows := "val f : list bool -> bool
let rec f [] = false
    and f (x :: xs) = if x then true else f xs"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  check t Spine.Tests.library ["++", "reverseAppend", "map_tr", "foldl", "foldr", "filter"] &&
    check t before ["endValue"] && check t rows ["f"]

-- The larger list and a termination directive cannot justify the call.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  !(Lem.Standard.linkSources t [("list.lem", (before.replace "x :: xs ->" "x :: tail ->") ++
    "\ndeclare termination_argument endValue = automatic")]).isOk

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Examples
