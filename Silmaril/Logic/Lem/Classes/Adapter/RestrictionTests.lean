module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Unsigned constrained bodies with nested quantifiers -/

namespace Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests
open Elaboration

private def lib := "
class (Probe 'a) val good : 'a -> bool end
instance (Probe bool) let good x = x end
"

private def choose := "
open import Lib
let choose rows = if (forall (row MEM rows) (x MEM row). good x) then \"yes\" else \"\"
"

private def client := "
open import Pick String Lib
assert empty : match toCharList (choose ([] : list (list bool))) with [] -> false | _ -> true end
assert hit : match toCharList (choose [[true]]) with [] -> false | _ -> true end
assert miss : match toCharList (choose [[true];[false]]) with [] -> false | _ -> true end
"

private def observed (t : Surface.Target) (body use : String) :=
  (Standard.linkSources t [("lib.lem", lib), ("string.lem", "val toCharList : string -> list char"),
    ("pick.lem", body), ("client.lem", use)]).map fun d =>
    let b := d.development
    let a := Core.Ty.param (0 : Fin 1)
    let expected : Core.Scheme := ⟨1, .arr (.prod (.arr a .bool) .bool)
      (.arr (.list (.list a)) Library.Scalar.string)⟩
    (decide ((b.world.lookup ["Pick", "choose"]).map Sigma.fst = some expected),
      b.claims.map Claim.run)

-- The earlier domain binds the name used in the next domain. The
-- same spelling in an outer scope may be shadowed by the first binder.
private def shadow := choose.replace "rows" "row"

private def invalid := [
  choose.replace "row MEM rows" "row MEM row",
  choose.replace "x MEM row" "x MEM false",
  choose.replace "x MEM row" "row MEM rows",
  choose.replace "good x" "if good x then rows else rows",
  choose.replace "good x" "good absent",
  choose.replace "x MEM row" "x IN row"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (observed t choose client).toOption == some (true, [true, true, false]) &&
    (observed t shadow client).toOption == some (true, [true, true, false]) &&
    (observed t (choose.replace "forall" "exists") client).toOption == some (true, [false, true, true]) &&
    !(observed t choose (client.replace "[[true]]" "[[[true]]]")).isOk &&
    invalid.all fun bad => !(observed t bad client).isOk

-- Planning this fallback never reserves a quantifier at the root.
example (ns : Namespace) (s : Surface.Span) (all : Bool) (bs : List (Surface.Binder Surface.Expr))
    (body : Surface.Expr) (fuel : Nat) :
    implicitUse ns fuel ⟨s, .quant all bs body⟩ = none := by cases fuel <;> rfl

-- An inference constraint cannot implement a quantifier in the runtime.
open scoped Silmaril.Logic.Lem.Shallow

private def sets := lem_files% ["probe.lem" =>
  "class (Probe 'a) val good : 'a -> bool end
   let result xs = if (forall (x IN xs). good x) then true else false"]

example (t : Surface.Target) (ok : t = .hol ∨ t = .isabelle)
    (q : (D : Core.TypeModel) → Standard.Predicates D) :
    (Standard.linkFiles t sets.val (some q)).toOption.isSome ∧
    (Standard.linkFiles t sets.val).toOption.isNone := by
  rcases ok with rfl | rfl <;> constructor <;> lem_rfl

end Silmaril.Logic.Lem.Classes.Adapter.RestrictionTests
