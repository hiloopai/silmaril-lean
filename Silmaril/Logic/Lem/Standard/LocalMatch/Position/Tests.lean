module

import Silmaril.Logic.Lem.Standard.LocalMatch.Position.Defs
meta import Silmaril.Logic.Lem.Standard.LocalMatch.Position.Defs

/-! # First index, missing elements, strict order and clamped insertion -/

namespace Silmaril.Logic.Lem.Standard.LocalMatch.Position.Tests

private def targets := [Surface.Target.hol, .isabelle]

#guard targets.all fun t => (run t fifo).toOption == some expected

-- Give explicit signatures to the two different kinds of match.
private def signed := (fifo.replace "let pos_before "
  "val pos_before : forall 'a. Eq 'a => list 'a -> 'a -> nat -> bool\nlet pos_before ").replace "let insert_at_nth "
  "val insert_at_nth : forall 'a. list 'a -> nat -> 'a -> list 'a\nlet insert_at_nth "

#guard targets.all fun t => (run t signed).toOption == some expected

-- Changes to the original expressions affect the corresponding observations.
#guard targets.all fun t => (run t (fifo.replace "pos_in' l e 0" "pos_in' l e 1")).toOption ==
  some (expected.1.set 0 false, expected.2)
#guard targets.all fun t => (run t (fifo.replace "m >= n" "m > n")).toOption ==
  some (expected.1.set 3 false, expected.2)

-- Check failures at the definition, even without a client.
#guard targets.all fun t =>
  [("Just n3,Just n1,Just n2", "Just n3,(Just n1,Just n2)"),
   ("Just n3,Just n1,Just n2", "Just n3,Just n1,Just n1"),
   ("| Nothing -> false", ""), ("m < n", "n < true"),
   ("take n l []", "List.take n l []"), ("let (fst,snd)", "let (fst,snd,more)")].all fun (x, y) =>
    !(linkSources t (inputs (fifo.replace x y))).isOk

end Silmaril.Logic.Lem.Standard.LocalMatch.Position.Tests
