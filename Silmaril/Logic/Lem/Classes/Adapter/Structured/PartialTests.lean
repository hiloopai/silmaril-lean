module

import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Independent holes and body constraints on first-order formal types -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Structured.PartialTests
open Elaboration
open scoped Shallow

-- Declining a template with a rigid parameter must compute in kernel replay.
example (s : Surface.Span) (x : String) (b : Surface.Ty) :
    PartialDomain.hasHoles ⟨s, .arrow ⟨s, .var x⟩ b⟩ = false := by cases b; rfl

-- Lem 3802cb04, tests/ident_backend/basic_type.lem:15.
private def input := lem_files% ["basic_type.lem" => "let test1 ( x : _ ) = x"]
private def h := lem_standard% input .hol
private def i := lem_standard% input .isabelle
private def hr := lem_export% h.development ["Basic_type","test1"] ⟨1, .arr (.param 0) (.param 0)⟩
private def ir := lem_export% i.development ["Basic_type","test1"] ⟨1, .arr (.param 0) (.param 0)⟩

example (A : HOL.Pointed) (x : A.carrier) : (lem_at% hr [A]) x = x := by lem_rfl
example (A : HOL.Pointed) (x : A.carrier) : (lem_at% ir [A]) x = x := by lem_rfl

-- Two layers of alias and a qualified diagonal operation, as in PPC
-- Utils. Use an observable Boolean operation for the small regression.
private def methods := "
type endpoints 'a 'b = 'a * 'b
type edge 'a 'b = endpoints 'a 'b
class (Probe 'a) val probe : 'a -> bool end
instance (Probe bool) let probe x = x end
val reverse : forall 'a. Probe 'a => edge 'a 'a -> edge 'a 'a
let reverse (x,y) = (y,x)
val observe : forall 'a. Probe 'a => edge 'a 'a -> bool
let observe (x,y) = probe x"

private def client := "
let keep x = (x : _)
let independent (x : _) (y : _) = x
let free (r : Methods.edge _ _) = r
let nested (x : list (_ * bool)) = x
let right (r : _ * (_ * _)) = r
let diagonal (r : Methods.edge _ _) =
  let reversed = Methods.reverse r in
  Methods.observe reversed
assert a : independent (keep true) (keep [true])
assert b : match free (false,[true]) with (x,_) -> x end
assert c : diagonal (false,true)
assert d : diagonal (true,false)"

private def run (t : Surface.Target) (src : String) :=
  (Standard.linkSources t [("methods.lem",methods), ("test.lem","import Methods " ++ src)]).map fun d =>
    let b := d.development
    let log := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let ctx := (inventory log (publicNames b.exports)).context
    let q := ctx.qualified.lookup ["Test","diagonal"]
    (q.map (·.plain), q.map fun v => v.needs.map fun g => (g.cls.path, g.param.val),
      b.claims.map Claim.run)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let sig : Core.Scheme := ⟨1, .arr (.prod (.param 0) (.param 0)) .bool⟩
  (run t client).toOption == some (some sig, some [(["Methods","Probe"],0)], [true,false,true,false])

private def bad := [
  "let bad (x:_) (x:_) = x",
  "let bad (r : Methods.edge _ _) = if r then true else false",
  "let bad (r : Methods.edge _ bool) = Methods.observe r assert no : bad ([true],false)",
  "let bad (r : Methods.edge _) = r",
  "let bad (r : missing _ _) = r",
  "type hidden 'a = bool let bad (r : hidden _) = r",
  "val bad : bool -> bool let bad (r : list _) = r",
  "val bad : bool * bool * bool -> bool let bad (r : _ * (_ * _)) = true",
  "val bad : _ -> bool let bad x = true",
  "val bad : bool -> list bool let bad x = (x : _)"]

#guard [Surface.Target.hol, .isabelle].all fun t => bad.all fun src =>
  (Surface.parseFileNamed "test.lem" src).isOk && !(run t src).isOk

end Silmaril.Logic.Lem.Classes.Adapter.Structured.PartialTests
