module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Reconstruction.Whole.Standard
meta import Silmaril.Logic.Lem.Reconstruction.Whole.Standard

/-! # Lexical imports, interleaved allocations and rejected changes -/

namespace Silmaril.Logic.Lem.Datatype.Nested.Link.ScopeTests
open Elaboration
open scoped Shallow
set_option maxRecDepth 60000

private def source : Sources := [
  ("use.lem", "import Trees
    module T = Trees
    let v : T.nest bool = T.More true (T.More T.Stop T.Stop)
    assert hit : match v with T.More b (T.More _ _) -> b | _ -> false end"),
  ("trees.lem", "type choose 'a 'b = 'b
    type nest 'a = Stop | More of 'a * nest (choose 'a (nest 'a))
    type steps 'a = Base of 'a | Shift of steps bool
    type tower 'a = Start of 'a | Up of tower (tower (tower 'a))
    type box = Box of nest bool")]

private def inspect (t : Surface.Target) : Bool :=
  match Standard.linkSources t source with
  | .error _ => false
  | .ok b =>
    let p := b.prepared.groups
    p.nested.map (fun g => dimensions g.family.layout) == [[[0], [3]], [[], [0, 2]]] &&
    p.indexed.length == 1 && (Reconstruction.Whole.readLinked? b).isSome &&
    b.development.claims.map Claim.run == [true]

#guard inspect .hol && inspect .isabelle

-- Cmm's abstract carrier substitution rebuilds the allocation ledger.
private def rebuilt (t : Surface.Target) : Bool :=
  let ss : Sources := [("cmm.lem", "type tid_hol = Tid_hol of nat
    type nest 'a = Stop | More of 'a * nest (nest 'a)
    type tid
    declare hol target_rep type tid = tid_hol
    type box = Box of nest bool
    assert hit : match Box (More true Stop) with Box (More b _) -> b | _ -> false end")]
  match Standard.linkSources t ss with
  | .error _ => false
  | .ok b => b.prepared.abstracts.length == 1 && b.prepared.groups.nested.length == 1 &&
      b.development.claims.map Claim.run == [true]

#guard rebuilt .hol && rebuilt .isabelle

-- Expanding the other projection erases the inner application.
private def regular (t : Surface.Target) : Bool :=
  let ss : Sources := [("trees.lem", "type choose 'a 'b = 'a
    type nest 'a = Stop | More of 'a * nest (choose 'a (nest 'a))")]
  match Standard.linkSources t ss with
  | .error _ => false
  | .ok b => b.prepared.groups.nested.isEmpty

#guard regular .hol && regular .isabelle

private def rejects (t : Surface.Target) : Bool :=
  let bad := ["type nest 'a = Stop | More of 'a * nest (nest 'a -> bool)",
    "type nest 'a = More of 'a * nest (nest 'a)",
    "type nest 'a = More | More of 'a * nest (nest 'a)",
    "type nest 'a = Stop | More of 'a * nest (nest 'a)
     let v = More true (More true Stop)"]
  bad.all (fun s => (Standard.linkSources t [("trees.lem", s)]).toOption.isNone) &&
    (Standard.linkSources t [source[1]!, ("unrelated.lem", "let v = Trees.More true Trees.Stop")]).toOption.isNone

#guard rejects .hol && rejects .isabelle

end Silmaril.Logic.Lem.Datatype.Nested.Link.ScopeTests
