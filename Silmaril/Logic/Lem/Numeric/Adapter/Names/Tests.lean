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
