module

public import Silmaril.Logic.Lem.Elaboration.Thms
import Silmaril.Logic.Lem.Pattern.Linker.Defs
import Silmaril.Logic.Lem.Datatype.Adapter.Defs
import Silmaril.Logic.Lem.Library.Adapter.Defs
import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Pattern.Linker.Defs
meta import Silmaril.Logic.Lem.Datatype.Adapter.Defs
meta import Silmaril.Logic.Lem.Library.Adapter.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks

/-! # Tuple patterns and match-directed parameter types with generated datatype views -/

namespace Silmaril.Logic.Lem.Pattern.Linker.TupleTests
open Core Elaboration Library

public def run (ss : Sources) (t := Surface.Target.hol) : Check (List Bool) := do
  let fs ← parseSources ss
  (Datatype.Adapter.prepareOver t (Scalar.types .unit) fs Scalar.heads).bind fun protectedTypes =>
    let P := protectedTypes.plan
    let lib := Library.Adapter.adapterAt t ((Scalar.realizes_types .unit).congr protectedTypes.agrees)
    let profile : Profile := {
      Evidence := Datatype.Adapter.Views P
      observations := fun v => v.observations
      extend := fun v ns _ R => v.covered ns R }
    let a := attach (P.adapter t) profile (fun i => P.views i)
    let hooks := ((lib.combine a rfl).combine (Directives.Linker.adapter t P.types) rfl).hooks
    (linkFilesWith _ _ hooks fs).map fun d => d.claims.map Claim.run

private def library := ("base.lem", "type ordering = LT | EQ | GT
  let orderingIsLess r = (match r with LT -> true | _ -> false end)
  let orderingIsGreater r = (match r with GT -> true | _ -> false end)
  let orderingIsEqual r = (match r with EQ -> true | _ -> false end)
  let boolCompare b1 b2 = match (b1, b2) with
    | (true, true) -> EQ
    | (true, false) -> GT
    | (false, true) -> LT
    | (false, false) -> EQ
  end")

private def client := ("use.lem", "open import Base module B = Base
  let accepts x y = match (y, x) with (B.GT, false) -> true | _ -> false end
  let (lt, eq, gt) = (boolCompare false true, (boolCompare false false, boolCompare true false))
  assert a : orderingIsLess lt
  assert b : orderingIsEqual eq
  assert c : orderingIsGreater gt
  assert d : orderingIsEqual (boolCompare true true)
  assert e : accepts false gt
  assert f : accepts false lt")

#guard (run [client, library] .hol).toOption == some [true, true, true, true, true, false]
#guard (run [client, library] .isabelle).toOption == some [true, true, true, true, true, false]

private def values (src : String) := (run [("test.lem", src)]).toOption

-- A flat pattern can contain an explicitly grouped product or a whole product
-- bound by one name. The final component need not have an atomic type.
#guard values "val take : forall 'a 'b. ('a * (bool * 'b)) -> 'b
  let take (x, _, y) = y
  let (a, (b,c), d, e, f, g) = (false, ((true,false), (true, (false, (true, (false,true))))))
  assert x : take (a, (c, d)) assert y : e assert z : f
  assert last : match g with (x,y) -> if x then a else b end" == some [true, false, true, true]

#guard values "type t = Stop | Item of bool
  let pick (x,y,z) = match (z, (x, y)) with
    | (Item v, true, [false]) -> v | _ -> false end
  assert yes : pick (true, ([false], Item true))
  assert no : pick (false, ([false], Stop))" == some [true, false]

#guard values "type t = A | B
  let f = function A -> false | B -> true end
  assert yes : f B assert no : f A" == some [true, false]

-- The local alias A shadows the constructor in the first row. Only the
-- second row determines the type of x. The earlier row still wins.
#guard values "type t = A | B
  assert a : let (_ as A) = true in
    (fun x -> match x with A -> A | true -> false end) true" == some [true]

private def rejects (src reason : String) : Bool :=
  match run [("test.lem", src)] with
  | .error e => e.message.contains reason
  | .ok _ => false

#guard rejects "let f x y = match (x,y) with (true,true) -> false end" "coverage"
#guard rejects "let f x = match x with _ -> false | true -> missing end" "unbound"
#guard rejects "let f x = match x with (true,false,true) -> true | (y,_,y) -> false end" "duplicate"
#guard rejects "let f x x = match x with false -> true | true -> false end" "duplicate"
#guard rejects "let f x = let x = true in match x with true -> true | _ -> false end" "parameter"
#guard rejects "type a = A | B type b = C | D
  let f x = match x with A -> true | C -> false | _ -> false end" "mismatch"
#guard rejects "type t 'a = None | Some of 'a
  let f x = match x with None -> true | _ -> false end" "parameter"
#guard rejects "val f : ((bool * bool) * bool) -> bool let f (x,y,z) = y" "product"

end Silmaril.Logic.Lem.Pattern.Linker.TupleTests
