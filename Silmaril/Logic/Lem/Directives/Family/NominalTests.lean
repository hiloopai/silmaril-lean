module

import Silmaril.Logic.Lem.Directives.Family.Sites
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Directives.Family.Sites
meta import Silmaril.Logic.Lem.Shallow.Standard

/-! # A polymorphic nominal datatype with two constructor arities -/

namespace Silmaril.Logic.Lem.Directives.Family.Tests
open Core
open scoped Shallow

private def tree := lem_files% [
  "tree.lem" => "type tree 'a = Leaf | Node of 'a * bool
val casesOf : forall 'a 'r. tree 'a -> 'r -> ('a -> bool -> 'r) -> 'r
let casesOf x leaf node = match x with Leaf -> leaf | Node y b -> node y b end
declare pattern_match exhaustive tree 'a = [ Leaf; Node ] casesOf"]

set_option maxRecDepth 65536
private abbrev Summary := Elaboration.Key × List (Elaboration.Key × Nat) × Option Elaboration.Key

private def run (t : Surface.Target) : Elaboration.Check (List Summary) :=
  match Standard.prepare t tree.val with
  | .error e => .error e
  | .ok p =>
    let joined := p.adapter.combine (adapter t p.types) rfl
    match Elaboration.linkFilesWith _ _ joined.hooks tree.val with
    | .error e => .error e
    | .ok b => .ok ((CrossTarget.Scheduled.sites b.files).filterMap fun a =>
        (checkSite t a).toOption.map fun q =>
          (q.key, List.ofFn fun i => ((q.members i).key, q.layout.count i), q.family.eliminator))

private def expected : List Summary :=
  [(["Tree", "tree"], [(["Tree", "Leaf"], 0), (["Tree", "Node"], 2)], some ["Tree", "casesOf"])]

private theorem hol : run .hol = .ok expected := by lem_rfl
private theorem isabelle : run .isabelle = .ok expected := by lem_rfl

end Silmaril.Logic.Lem.Directives.Family.Tests
