module

import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine
import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! Compare the live native export to the seven linked declarations.
Only the first-order table runs. Lean checks its origin for *every*
background vocabulary admitting the two fresh types. -/

open Silmaril.Logic HOL4 HOL4.FromLem
open HOL4.FromLem.Datatype.Indexed.Ground.Vine
open Basic.Lowering.Domains (typeFields)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] specialized published after
attribute [local irreducible] Lem.ToIsabelle.Variant.Ground.Example.checked Lem.ToIsabelle.Variant.Indexed.Example.g

private def records {ss : Lem.Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
    (u : Datatype.Indexed.Vine.Client d) {O : TypeOps} (B : Library O) (s : Signature O) :
    Option (List (List String)) := do
  let cs ← routes.val.mapM fun route => do
    let f ← s.lookup route.target
    return [route.target.thy, route.target.name] ++ typeFields f.type
  let ds ← [u.bud.key, u.read.key, u.fallen.key].mapM fun key => do
    let q ← Basic.Lowering.Comparator.generated? d key
    let z ← d.development.world.lookup key
    return [q.thy, q.name] ++ typeFields (ty B z.1.body)
  return cs ++ ds

private def ground : List (List String) :=
  let v := ["vine", "vine2", toString 0]
  let k := ["vine", "knot3", toString 0]
  let b := ["min", "bool", "0"]
  let fn := ["min", "fun", "2"]
  let pair := ["pair", "prod", toString 2]
  [["vine", "Leaf"] ++ fn ++ b ++ v,
   ["vine", "Rise"] ++ fn ++ pair ++ b ++ k ++ v,
   ["vine", "Load"] ++ fn ++ pair ++ b ++ b ++ k,
   ["vine", "Back"] ++ fn ++ ["list", "list", toString 1] ++ v ++ k,
   ["client", "bud"] ++ fn ++ b ++ v,
   ["client", "read"] ++ fn ++ v ++ b,
   ["client", "fallen"] ++ v]

private theorem origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) :
    records specialized after (pins B hv hk).library (published B hv hk).intro.target = some ground := by lem_rfl

run_elab do
  for n in [``origin, ``interpretable, ``judgments, ``specialized_equation, ``kernel, ``rejects,
      ``constructor_keys, ``bud_eq, ``reader_back, ``fallen_eq, ``hit_valid, ``miss_invalid] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

public def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the native type table")
  let native := ((← IO.FS.readFile file).trimAscii.toString.splitOn "\n").map (·.splitOn " ")
  unless native == ground do throw (IO.userError "different HOL4 declarations")
  IO.println "Checked four qualified constructors and three client schemes."
