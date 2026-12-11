module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! Pinned unsigned comparisons and their SetType instances. See patterns.sh. -/

open Silmaril.Logic.Lem

private def slice (text : String) (ranges : List (Nat × Nat)) :=
  let lines := text.splitOn "\n"
  String.intercalate "\n" (ranges.flatMap fun (first, last) =>
    (lines.drop (first - 1)).take (last - first + 1))

/-- The operands are in increasing order under the chosen payload methods. -/
private def grid (name cmp : String) (values : List String) : List String :=
  values.zipIdx.flatMap fun (a, i) => values.zipIdx.map fun (b, j) =>
    let tag := if i < j then "Less" else if i == j then "Equal" else "Greater"
    s!"assert {name}_{i}_{j} : orderingIs{tag} ({cmp} {a} {b})"

private def client : String := "open import Bool Basic_classes Maybe Either
val heteroM : forall 'a 'b. ('a -> 'b -> ordering) -> maybe 'a -> maybe 'b -> ordering
let heteroM = maybeCompare
val heteroE : forall 'a 'b 'c 'd. ('a -> 'b -> ordering) -> ('c -> 'd -> ordering) ->
  either 'a 'c -> either 'b 'd -> ordering
let heteroE = either_setElemCompare
let rev x y = boolCompare y x
val mixed : bool -> (bool * bool) -> ordering
let mixed b (_, c) = boolCompare b c
assert optionMixed : orderingIsLess (heteroM mixed (Just false) (Just (false,true)))
assert sumMixed : orderingIsGreater (heteroE rev mixed (Right true) (Right (true,false)))
" ++ String.intercalate "\n" (
    grid "maybe" "maybeCompare boolCompare" ["Nothing", "(Just false)", "(Just true)"] ++
    grid "either" "either_setElemCompare boolCompare rev"
      ["(Left false)", "(Left true)", "(Right true)", "(Right false)"])

public def main (args : List String) : IO Unit := do
  if args == ["--client"] then return ← IO.println client
  let [dir] := args | throw (IO.userError "expected the pinned Lem library directory")
  let read := fun file => IO.FS.readFile (System.FilePath.mk dir / file)
  let basic := slice (← read "basic_classes.lem") [(5, 10), (86, 129), (263, 265), (280, 289)]
  let imports := "open import Bool Basic_classes\n"
  let mb := slice (← read "maybe.lem") [(15, 32), (60, 69)]
  let sum := slice (← read "either.lem") [(13, 32), (59, 69), (79, 82)]
  let sources := [("bool.lem", ← read "bool.lem"), ("basic_classes.lem", basic),
    ("maybe.lem", imports ++ mb), ("either.lem", imports ++ sum)]
  for target in [Surface.Target.hol, .isabelle] do
    let check := (Standard.linkSources target sources).bind fun lib =>
      Standard.linkAfter lib [("use.lem", client)]
    match check with
    | .error e => throw (IO.userError (toString e))
    | .ok linked =>
      let w := linked.development.world
      for (orig, asName) in [(["Maybe", "maybeCompare"], "heteroM"), (["Either", "either_setElemCompare"], "heteroE")] do
        let some c := w.lookup orig | throw (IO.userError s!"missing {repr orig}")
        let some f := w.lookup ["Use", asName] | throw (IO.userError s!"missing {asName}")
        unless c.1 == f.1 do throw (IO.userError s!"unexpected type of {repr orig}")
      let claims := linked.development.claims
      unless claims.length == 22 + 9 + 4 + 27 && claims.all Elaboration.Claim.run do
        throw (IO.userError "missing or false assertion")
  IO.println "Both targets checked two unsigned schemes, four Either matches and 27 comparisons."
