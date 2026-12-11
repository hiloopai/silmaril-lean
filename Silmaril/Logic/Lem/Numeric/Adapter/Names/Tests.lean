module

import Silmaril.Logic.Lem.Numeric.Adapter.Names.Thms
import Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Numeric.Source.Pattern.Tests
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Original size-indexed definitions in a restricted Lem scope -/

namespace Silmaril.Logic.Lem.Numeric.Adapter.Names.Tests
open Elaboration

private def both (p : Surface.Target → Bool) := [Surface.Target.hol, .isabelle].all p

-- The two original name sections and the numeric declarations from
-- tests/ident_backend/basic_type.lem (NOTICES/Lem/LICENSE).
private def sample := "type t5 [name = \"nv*\"] = NV of bool | NVC of nat
type t6 [name = \".+_ty$\\\\|ty[0-9 ']*$\"] = | Void
let test17 (nv : t5) = nv
" ++ Source.PatternTests.types

#guard both fun t => Id.run do
  let .ok d := Standard.linkSources t [("basic_type.lem", sample)] | return false
  let w := d.development.world
  return ["test11", "test14", "test15", "test18", "test19"].all (fun x => (w.familyAt ["Basic_type",x]).isSome)
    && (w.lookup ["Basic_type", "test17"]).isSome

private def lib := [("decl.lem", "type ticket ''n [name = \"tk\"] = Ticket of vector bool ''n"),
  ("mid.lem", "include import Decl type alias ''w = ticket ''w")]

private def probe (t : Surface.Target) (text : String) : Bool :=
  (Standard.linkSources t (lib ++ [("use.lem", "import Mid module V = Mid " ++ text)])).isOk

#guard both fun t =>
  ["let keep (tk0 : V.alias ''n) = tk0",
   "val f : forall ''n. V.alias ''n -> bool let f tk = true",
   "val f : forall 'a ''n. 'a -> vector bool ''n -> 'a let f tk xs = tk",
   "val f : forall ''n. ''n >= 1 => vector bool ''n -> bool let f xs = xs.[0]"].all (probe t)

#guard both fun t =>
  ["let keep (bad : V.alias ''n) = bad",
   "val f : forall ''n. V.alias ''n -> bool let f bad = true",
   "val f : forall 'a ''n. 'a -> vector bool ''n -> 'a let f bad xs = bad",
   "let keep (tk : V.alias ''n) = let bad = tk in bad",
   "let keep (tk : V.alias ''n) = (fun (bad : V.alias ''n) -> bad) tk",
   "val f : forall ''n. vector bool ''n -> bool let f xs = xs.[0]"].all fun src => !(probe t src)

-- The module alias and the transparent abbreviation both retain Decl.ticket.
-- A discarded vector element or match input can still contain restricted sites.
private def vectors := "let read (tk : V.alias 1) =
  match tk with V.Ticket v -> (v : vector bool 1).[0] end
let pick (tk1 : V.alias 1) (tk2 : V.alias 1) = ([|tk1;tk2|].[1 .. 2]).[0]
let noneLeft (tk : V.alias 1) = [|tk|].[1 .. 1]
let vacant = ([||] : vector (V.alias 1) 0)
let yes = V.Ticket [|true|]
let no = V.Ticket [|false|]
assert hit : read (pick no yes)
assert miss : read (pick yes no)"

private def paired (x : String) : List String :=
  ["let f (v : vector (V.alias 1) 2) = let " ++ x ++ " = v.[0] in " ++ x,
   "let f (tk : V.alias 1) = [|tk;(let " ++ x ++ " = tk in tk)|].[0]",
   "let f (tk : V.alias 1) = match [|tk|].[0] with " ++ x ++ " -> true end",
   "let f (" ++ x ++ " : V.alias 1) = match [|" ++ x ++ "|].[0] with _ -> false end"]

-- Length variables and identifiers are different namespaces. Giving them
-- the same spelling cannot license a term as a bound, or a bad term binder.
private def symbolic := "val f : forall ''tk. V.alias ''tk -> vector bool (''tk + 1) -> bool
let f tk v = v.[''tk]"

private def clients : List (String × Except String (List Bool)) :=
  [(vectors, .ok [true,false]), (symbolic, .ok []),
   (symbolic.replace "let f tk v" "let f bad v", .error "variable name bad is restricted"),
   (symbolic.replace "(''tk + 1)" "''tk", .error "unproved strict index bound")] ++
  (paired "tk1").map (·, .ok []) ++
  (paired "bad").map (·, .error "variable name bad is restricted at Decl.ticket") ++
  [("tk", "expected a length"), ("''tk", "unbound length"), ("1", "index outside"),
   ("1 .. 0", "reversed or out-of-range"), ("0 .. 2", "reversed or out-of-range")].map
    fun (i, msg) => ("let f (tk : V.alias 1) = [|tk|].[" ++ i ++ "]", .error msg)

#guard both fun t => Id.run do
  let .ok d := Standard.linkSources t lib | return false
  for (text, expected) in clients do
    let src := [("use.lem", "import Mid module V = Mid " ++ text)]
    for outcome in [Standard.linkSources t (lib ++ src), Standard.linkAfter d src] do
      match outcome, expected with
      | .ok q, .ok vals => unless q.development.claims.map Claim.run == vals do return false
      | .error e, .error msg => unless e.message.contains msg do return false
      | _, _ => return false
  return true

-- A dictionary shifts the visible argument positions. A family whose
-- first *visible* domain is the restricted alias cannot use this rule.
#guard both fun t => Id.run do
  let c := ("cls.lem", "class (Seen 'a) val see : 'a -> bool end")
  let spec := "val f : forall 'a ''n. Seen 'a; ''n >= 1 => V.alias ''n -> 'a -> bool
let f bad tk = see tk"
  let test := fun (r : String) => match Standard.linkSources t [c,
    ("decl.lem", "type ticket ''n " ++ r ++ " = Ticket of vector bool ''n"),
    ("mid.lem", "include import Decl type alias ''w = ticket ''w"),
    ("use.lem", "open import Cls import Mid module V = Mid " ++ spec)] with
    | .ok _ => "ok"
    | .error err => toString err
  return test "" == "ok" && (test "[name = \"tk\"]").contains "adapted declaration"

-- Probe the same checked source job with a conflicting publication.
#guard both fun t => Id.run do
  let .ok d := Standard.linkSources t [("basic_type.lem", sample)] | return false
  let some (.install s node pub) := d.development.files.jobs.find? (fun j => match j with
    | .install _ _ p => p.families == ["test19"]
    | _ => false)
    | return false
  let rs := d.development.files.jobs.flatMap NameRestriction.introduced
  let check := fun p => (installed rs 128 s node p d.development.world).isOk
  return !rs.isEmpty && check pub && !check {} && !check {pub with families := ["test11"]} &&
    !check {pub with values := ["unexpected"]}

end Silmaril.Logic.Lem.Numeric.Adapter.Names.Tests
