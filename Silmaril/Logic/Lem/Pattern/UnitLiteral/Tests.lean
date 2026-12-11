module

import Silmaril.Logic.Lem.Pattern.UnitLiteral.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Unit binders and nested, shadowing tuple lets in a linked client -/

namespace Silmaril.Logic.Lem.Pattern.UnitLiteral.Tests
open Elaboration
open scoped Shallow

private def inputs := lem_files% [
  "client.lem" => "open import Base
let pass () x =
  let (x,y) = pair x in
  let (x,y) = (y,x) in
  if x then false else y
let run = pass ()
assert one : run true
assert other : run false",
  "base.lem" => "val pair : bool -> bool * bool let pair b = (b, false)"]

private def check (t : Surface.Target) :=
  (Standard.linkFiles t inputs.val).map fun d => d.2.claims.map Claim.run

example : check .hol = .ok [true, false] := by lem_rfl
example : check .isabelle = .ok [true, false] := by lem_rfl

private def linked := lem_standard% inputs .hol
private def ref := lem_export% linked.development ["Client", "run"] ⟨0, .arr .bool .bool⟩
private def run : Bool → Bool := lem_at% ref []

-- The earlier x is visible in each initializer. The final x is false.
example (b : Bool) : run b = b := by lem_rfl

private def rejects (s : String) :=
  [Surface.Target.hol, .isabelle].all fun t => !(Standard.linkSources t [("test.lem", s)]).isOk

#guard rejects "val bad : bool -> bool let bad () = true"
#guard rejects "type token = | Token val bad : token -> bool let bad () = true"
#guard rejects "let bad () = let (x,x) = (true,false) in x"
#guard rejects "let bad () = let (x,y) = (true,y) in x"
#guard rejects "let bad () = let (x,y,z) = (true,(true,false)) in z"
#guard rejects "let bad () = match false with true -> true end"

end Silmaril.Logic.Lem.Pattern.UnitLiteral.Tests
