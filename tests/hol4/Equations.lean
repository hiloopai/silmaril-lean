module

import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Observer
import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Reader
meta import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Reader
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals
import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Domains.Defs
meta import Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Vine.Saved.Observer
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! Compare each live closed HOL4 theorem to the corresponding
sorted equation. The executable side uses only first-order syntax. -/

open Silmaril.Logic HOL4 HOL4.FromLem
open HOL4.FromLem.Datatype.Indexed.Ground.Vine
open Basic.Lowering.Domains (typeFields)
open scoped Lem.Shallow
set_option maxRecDepth 30000
attribute [local irreducible] specialized Datatype.Indexed.Vine.original Saved.ids Saved.Reader.patterns Table.rows Table.erase

private def fields {O : TypeOps} {S : Signature O} {Γ : List (Ty O 0)} {A : Ty O 0} :
    Term S Γ A → List String
  | .bool b => [if b then "true" else "false"]
  | .var i => ["bound", toString i.index.val]
  | .const c _ => ["const", c.key.thy, c.key.name] ++ typeFields c.type
  | .lam a t => "abs" :: typeFields a ++ fields t
  | .app f x => "app" :: fields f ++ fields x
  | .eq x y => "eq" :: fields x ++ fields y
  | .choice _ => ["unsupported"]

private def ground : Lem.Core.Ty 0 → List String
  | .bool => ["min", "bool", "0"]
  | .list a => ["list", "list", toString 1] ++ ground a
  | .prod a b => ["pair", "prod", toString 2] ++ ground a ++ ground b
  | .arr a b => ["min", "fun", "2"] ++ ground a ++ ground b
  | .named ⟨["Vine"], name, 0, 0⟩ .. => ["vine", name, toString 0]
  | _ => ["unsupported"]

private def expected {n} : Table.Tree n → List String
  | .bool b => [if b then "true" else "false"]
  | .var i => ["bound", toString i.val]
  | .global r => let q := Table.keys r.sym.val; ["const", q.thy, q.name] ++ ground r.type
  | .lam a x => "abs" :: ground a ++ expected x
  | .app f x => "app" :: expected f ++ expected x

private def equations : List (List String) :=
  Table.clients.zipWith (fun r t => "eq" :: expected (n := 0) (.global r) ++ expected t)
    [Table.budBody false, Table.readBody, Table.fallenBody]

/-- Equality of the serialized *whole* propositions at every vocabulary
admitting the two fresh nominal types. -/
private theorem origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) :
    ((Table.rows (Named.library B hv hk)).map fun u => fields u.equation) = equations := by lem_rfl

private def quantified (a : Lem.Core.Ty 0) (b : List String) :=
  ["eq", "abs"] ++ ground a ++ b ++ ["abs"] ++ ground a ++ ["true"]

private def universal : List String :=
  let xs := Lem.Core.Ty.list Table.vType
  let arg : Table.Tree 2 := .app (.var 0) (.var 1)
  quantified xs (quantified (.arr xs .bool)
    ("eq" :: expected (Table.call Table.read (Table.call Table.bud arg)) ++ expected arg))

private theorem open_law {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) :
    fields (Datatype.Indexed.Ground.Client.comparison (Table.link (Named.library B hv hk))
      HigherOrder.lhs HigherOrder.arg) = universal := by lem_rfl

private def branches : List (List String) :=
  Cases.probes.map fun p => "eq" :: expected p.branch.left.erase ++ expected p.branch.right.erase

private theorem branch_origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) :
    (Cases.sentences (Named.library B hv hk)).map fields =
      equations.take 1 ++ equations.drop 2 ++ branches := by lem_rfl

private def observer : List String :=
  let body (b : Bool) := expected (Saved.Observer.watchTree Table.bud Table.fallen b)
  "eq" :: quantified (.arr Table.vType .bool) ("eq" :: body true ++ body false) ++ ["false"]

private theorem watch_origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none)
    {a : Lem.Core.Ty 0} (hr : Table.bud.type = .arr .bool a) (hs : Table.fallen.type = a) :
    fields ((Datatype.Indexed.Ground.Client.comparison (Table.link (Named.library B hv hk))
      (Saved.Observer.watch Table.bud Table.fallen true hr hs)
      (Saved.Observer.watch Table.bud Table.fallen false hr hs)).eq (.bool false)) = observer := by
  cases hs; lem_rfl

private theorem observer_origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) :
    fields (Saved.Observer.negative (Named.library B hv hk)) = observer :=
  watch_origin B hv hk Saved.Observer.bty Saved.Observer.fty

private def signed (b : Bool) : List String :=
  let x : Table.Tree 0 := if b then Table.call Table.bud (.bool true) else .global Table.fallen
  "eq" :: expected (Table.call Table.read x) ++ expected (n := 0) (.bool b)

private theorem signed_origin {O : TypeOps} (B : Library O) (hv : O v = none) (hk : O k = none) (b : Bool) :
    fields (Saved.Reader.signed B hv hk b) = signed b := by cases b <;> lem_rfl

/-- Omit the inner tag in the actual saved HOL selection. The common
test returns none on an ill-typed mutation and some false on rejection. -/
private def unsafeRead? : Option Bool :=
  Lem.ToIsabelle.Variant.Ground.Example.Saved.dropInner? (w := HigherOrder.sw) (v := HigherOrder.tw)
    (ns := Saved.ids) Saved.Reader.patterns.translate? ["Client", "read"]

private theorem missing_guard : unsafeRead? = some false := by lem_rfl

run_elab do
  for n in [``origin, ``open_law, ``branch_origin, ``observer_origin, ``Saved.generated, ``Saved.missing_reader,
      ``Saved.slice, ``Saved.values_iff, ``Saved.Observer.matched, ``Saved.Observer.transfer, ``Saved.Observer.signed,
      ``signed_origin, ``missing_guard, ``Saved.Reader.clauses_iff, ``Saved.Reader.generated, ``Saved.Reader.same_claim,
      ``Saved.Reader.transfer, ``Saved.Reader.holds, ``Saved.Observer.witness, ``Datatype.Indexed.Ground.Client.value, ``Cases.determines, ``Cases.incomplete,
      ``Cases.separate, ``Cases.value, ``Cases.higher_order, ``Named.cases_iff, ``Named.cases_consistent, ``Named.cases_outcomes,
      ``Datatype.Indexed.Ground.Client.Probe.agrees_iff, ``Table.separate, ``Table.missing, ``Table.wrong_flag, ``Named.joint_iff,
      ``Named.checked_outcomes, ``Named.consistent, ``HigherOrder.valid, ``Datatype.Indexed.Ground.Client.Row.rebound_value,
      ``Datatype.Indexed.Ground.Client.rebind, ``Datatype.Indexed.Ground.Client.checked_iff] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {n}"

public def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the native theorem table")
  unless Saved.bud?.isSome && Saved.fallen?.isSome do
    throw (IO.userError "could not translate the saved ground clients")
  unless Saved.Reader.read?.isSome && unsafeRead? == some false do
    throw (IO.userError "incorrect guarded reader")
  for b in [true, false] do
    unless (Saved.Reader.claim? b b).isSome && (Saved.Reader.claim? b (!b)).isNone do
      throw (IO.userError "incorrect generated claim")
    unless (Saved.Observer.check? b b).isSome && (Saved.Observer.check? b (!b)).isNone do
      throw (IO.userError "incorrect observer operands")
  let native := ((← IO.FS.readFile file).trimAscii.toString.splitOn "\n").map (·.splitOn " ")
  unless native == equations ++ [universal] ++ branches ++ [observer, signed true, signed false] && !native.flatten.contains "unsupported" do
    throw (IO.userError "different HOL4 theorem statements")
  IO.println "Checked three HOL4 definitions, the higher-order law, three reader equations, the observer refutation and both signed claims."
