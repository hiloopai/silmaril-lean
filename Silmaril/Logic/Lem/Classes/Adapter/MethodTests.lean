module

import Silmaril.Logic.Lem.Classes.Source.Thms
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Formal parameters and explicit lambdas in instance bodies -/

namespace Silmaril.Logic.Lem.Classes.Adapter.MethodTests

private def declaration := "class (C 'a) val c : 'a -> bool end\n"
private def boolean := declaration ++ "instance (C bool) let c "
private def pair := declaration ++ "instance forall 'a 'b. (C ('a * 'b)) let c "

private def link (t : Surface.Target) (src : String) :=
  (Standard.linkSources t [("probe.lem", src)]).map fun b =>
    b.development.claims.map Elaboration.Claim.run

private def bad (t : Surface.Target) (src : String) :=
  match link t src with
  | .error e => e.message == "instance method arguments must be distinct variables"
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["x = x", "_x = true", "(x) = x", "(x:bool) = x", "(((x:bool))) = x", "= fun _ -> true"].all
    (fun b => (link t (boolean ++ b ++ " end assert a : c true")).toOption == some [true]) &&
    (link t (pair ++ "= fun (x,y) -> false end assert a : c (true,false)")).toOption == some [false]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  ["_", "(_:bool)", "true", "(x as y)"].all (fun p => bad t (boolean ++ p ++ " = true end")) &&
    bad t ((boolean.replace "-> bool" "-> 'a -> bool") ++ "x (x:bool) = true end") &&
    bad t (pair ++ "(x,y) = true end") &&
    bad t (pair ++ "((x,y) : 'a * 'b) = true end") &&
    bad t ((boolean.replace "val c" "val {coq} c") ++ "_ = true end") &&
    bad t (declaration ++ "default_instance forall 'a. (C 'a) let c _ = true end")

-- A single constructor also covers the whole type. Exhaustiveness
-- does not turn its pattern into a variable at this declaration.
private def token := "type token = | Wrap\n" ++ declaration ++ "instance (C token) let c "

#guard [Surface.Target.hol, .isabelle].all fun t =>
  bad t (token ++ "Wrap = true end") && bad t (token ++ "(Wrap:token) = true end") &&
    (link t (token ++ "x = true end assert a : c Wrap")).toOption == some [true]

end Silmaril.Logic.Lem.Classes.Adapter.MethodTests
