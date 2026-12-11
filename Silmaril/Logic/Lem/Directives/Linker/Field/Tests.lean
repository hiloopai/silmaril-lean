module

import all Silmaril.Logic.Lem.Directives.Linker.Field.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Infer
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Record
meta import Silmaril.Logic.Lem.Standard.VerifiedTargets.Sites
meta import Lean.Util.CollectAxioms

/-! # Two namespaces and a field replacement that disagrees with projection -/

namespace Silmaril.Logic.Lem.Directives.Linker.Field.Tests
open Elaboration
open scoped Shallow
set_option maxRecDepth 65536

private def parsed := lem_files% ["pairs.lem" => "
type row = <| flag : bool; other : bool |>
declare ascii_rep field flag = `alias`
declare hol target_rep field alias r = r.other
declare isabelle target_rep field alias r = r.other
declare ocaml target_rep field alias r = r.other
let v = <| alias = true; other = false |>
let readField r = r.alias
let candidate r = r.other
assert selected : readField v
assert alternative : candidate v"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def sources := (fun {ss} (_ : Shallow.Parsed ss) => ss) parsed
private def project (isa : Bool) :=
  parsed.standard (target isa) (by cases isa <;> lem_rfl)

private theorem checked (isa : Bool) : Standard.linkSources (target isa) sources = .ok (project isa) :=
  parsed.standard_ok _

private theorem obligations (isa : Bool) :
    (project isa).foreignSites.map Standard.VerifiedTargets.termKey? = [none] := by
  cases isa <;> lem_rfl

private def observe (t : Surface.Target) (ss : Sources) :=
  (Standard.linkSources t ss).toOption.map fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t => observe t sources == some [true, false]

-- Import just one field from an otherwise unopened module. A value of
-- the same spelling can have its own ASCII and target slots.
private def base := "type row = <| flag : bool; other : bool |> let flag = false "
private def bridge := "import Base
  declare ascii_rep field Base.flag = `exposed`
  declare ascii_rep function Base.flag = `exposed`
  declare {hol} ascii_rep field exposed = `display`
  declare hol target_rep field exposed r = r.Base.other
  declare hol target_rep function exposed = false"
private def client := "open import Bridge
  let v = <| exposed = true; Base.other = false |>
  let u = <| v with Bridge.exposed = false |>
  assert value : exposed
  assert slot : v.Bridge.exposed
  assert update : u.Base.flag"

private def imported (t : Surface.Target) : Bool := Id.run do
  let .ok a := Standard.linkSources t [("base.lem", base), ("bridge.lem", bridge)] | return false
  let ns := publicNames a.development.exports
  let some m := ns.moduleAt ["Bridge"] | return false
  let key := ["Base", "flag"]
  let .ok b := Standard.linkAfter a [("client.lem", client)] | return false
  return m.val.fieldAt ["exposed"] == some key && m.val.values.lookup "exposed" == some key &&
    (m.val.fieldAt ["display"]).isNone && (m.val.fieldAt ["other"]).isNone &&
    (presentation m.val t ⟨.field, key⟩).ascii == some (if t == .hol then "display" else "exposed") &&
    (presentation m.val t ⟨.function, key⟩).ascii == some "exposed" &&
    b.development.claims.map Claim.run == [false, true, false] &&
    b.foreignSites.map Standard.VerifiedTargets.termKey? == (if t == .hol then [none] else []) &&
    !(Standard.linkAfter a [("bad.lem", client.replace "v.Bridge.exposed" "v.Bridge.display")]).isOk

#guard imported .hol && imported .isabelle

private def aliases := base ++ "declare ascii_rep field flag = `alias` "
private def field := "declare hol target_rep field alias "
private def ok (s : String) := (Standard.linkSources .hol [("pairs.lem", s)]).isOk

#guard ok (aliases ++ field ++ "r = flag")
#guard ok (aliases ++ field ++ "= fun r -> r.other")
#guard ok (aliases ++ field ++ "= `Backend.get`")
#guard ok (aliases ++ field ++ "= infix `!!`")
#guard observe .hol [("pairs.lem", aliases ++ field ++ "= ;; assert value : flag")] == some [false]
#guard ok ("type cell 'a = <| call : 'a -> bool; test : 'a -> bool |> " ++
  "declare hol target_rep field call r x = r.test x")
#guard !(ok ("type cell 'a = <| it : 'a |> declare hol target_rep field it r = true"))

#guard ["r = r", "r x = true", "r = r.alias", "r = r.flag",
  "r = true declare hol target_rep field flag r = false"].all fun rhs => !(ok (aliases ++ field ++ rhs))
#guard !(ok (aliases ++ "declare hol target_rep function alias = false"))
#guard !(ok (base ++ "declare ascii_rep field flag = `a.b`"))
#guard !(ok ("let flag = true declare ascii_rep field flag = `alias`"))
#guard !(ok (aliases ++ "let v = <| alias = true; flag = false; other = true |>"))

/-- Reuse the exact Lean test inputs with the pinned Lem executable. -/
public def oracleInputs : List (List (String × String)) :=
  [sources, [("base.lem", base), ("bridge.lem", bridge), ("client.lem", client)]]

run_elab do
  for name in [``checked, ``obligations, ``Step.frame_eq, ``Subject.canonical, ``Subject.agreement_iff,
      ``Standard.Linked.fieldAscii, ``Standard.Linked.fieldRepresentation, ``Standard.Linked.replacement,
      ``external_site, ``spellings, ``exported_shapes, ``value_names] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.Field.Tests
