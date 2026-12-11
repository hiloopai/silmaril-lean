module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Unsigned definitions with dictionary and scalar operands -/

namespace Silmaril.Logic.Lem.Classes.Adapter.ProposalTests

private def lib := "
class (Probe 'a) val inspect : 'a -> bool end
instance (Probe bool) let inspect x = x end
val size : forall 'a. Probe 'a => 'a -> bool
let size x = inspect x
val fmt : string -> bool -> string
let fmt s ok = if ok then s else \"\"
"

private def migration := "
import Lib
module Set = struct
  include Lib
  let lem_transform cardinal = Lib.size
end
let render x = Lib.fmt \"{\" (Set.cardinal x)
"

private def client := "
import Migration Lib String
assert cardinal : Migration.Set.cardinal true
assert hit : match String.toCharList (Migration.render true) with [c] -> true | _ -> false end
assert miss : match String.toCharList (Migration.render false) with [c] -> true | _ -> false end
"

private def run (t : Surface.Target) (body use : String) :=
  (Standard.linkSources t [("string.lem", "val toCharList : string -> list char"),
    ("lib.lem", lib), ("migration.lem", body), ("client.lem", use)]).map fun b =>
    let sig := fun k => (b.development.world.lookup k).map Sigma.fst
    let a := Core.Ty.param (0 : Fin 1)
    let expected : Core.Scheme := ⟨1, .arr (.prod (.arr a .bool) .bool) (.arr a Library.Scalar.string)⟩
    (decide (sig ["Migration", "render"] = some expected ∧
      sig ["Migration","Set","cardinal"] = sig ["Lib","size"]), b.development.claims.map Elaboration.Claim.run)

private def rejected := [
  migration.replace "lem_transform cardinal" "lem_transform {hol;isabelle} cardinal",
  migration.replace "Set.cardinal x" "Set.missing x",
  migration.replace "\"{\"" "false",
  migration.replace "render x" "render x x",
  migration.replace "let render" "val render : forall 'a. 'a -> string let render"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t migration client).toOption == some (true, [true, true, false]) &&
    (run t (migration.replace "\"{\"" "\"{}\"") client).toOption == some (true, [true, false, false]) &&
    !(run t migration (client.replace "render true" "render [true]")).isOk &&
    rejected.all fun bad => !(run t bad client).isOk

-- The pair and byte string from the Standard display client. The local
-- pair instance selects its first string only when the second is empty.
private def display := "
open import String
class (Show 'a) val show : 'a -> string end
instance (Show bool) let show x = if x then \"yes\" else \"\" end
instance (Show string) let show x = x end
instance forall 'a 'b. Show 'a, Show 'b => (Show ('a * 'b))
  let show = fun (x,y) -> match toCharList (show y) with [] -> show x | _ -> show y end
end
"

private def probe := "
open import String Display
let pair = show (\"abc\", false)
let high = show (toString [#'\\xFF'; #'\\x22'; #'\\x00'])
let both x = show (\"a\", x)
let select x = let s = if x then \"a\" else \"b\" in show (s, x)
assert pair_size : match toCharList pair with [a;b;c] -> true | _ -> false end
assert high_size : match toCharList high with [a;b;c] -> true | _ -> false end
assert both_size : match toCharList (both false) with [a] -> true | _ -> false end
assert changed : match toCharList (both true) with [a] -> true | _ -> false end
assert local_size : match toCharList (select false) with [a] -> true | _ -> false end
"

private def shown (t : Surface.Target) (body : String) :=
  (Standard.linkSources t [
    ("string.lem", "val toCharList : string -> list char val toString : list char -> string"),
    ("display.lem", display), ("probe.lem", body)]).map fun b => b.development.claims.map Elaboration.Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (shown t probe).toOption == some [true, true, true, false, true] &&
    !(shown t (probe.replace "both false" "both [false]")).isOk &&
    !(shown t (probe.replace "#'\\x22'" "false")).isOk

end Silmaril.Logic.Lem.Classes.Adapter.ProposalTests
