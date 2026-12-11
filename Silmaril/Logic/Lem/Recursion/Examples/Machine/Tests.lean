module

import Silmaril.Logic.Lem.Recursion.Examples.Machine.Input
meta import Silmaril.Logic.Lem.Recursion.Examples.Machine.Input
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Executable controls on the inferred dictionary and the decrease check -/

namespace Silmaril.Logic.Lem.Recursion.Examples.Machine.Tests

private def text (file : String) := (sources.lookup (file ++ ".lem")).getD ""

-- No equality override. A downstream module supplies a deliberately
-- nonstandard instance. The countdown varies the state on every call.
private def inputs : Elaboration.Sources := [
  ("num.lem", text "num"),
  ("maybe.lem", text "maybe"),
  ("list.lem", text "list"),
  ("basic_classes.lem", "class ( Eq 'a )
  val (=) : 'a -> 'a -> bool
end"),
  ("client.lem", "open import Num Maybe List Basic_classes
let rec locate l e (acc : nat) =
  match l with
  | x :: xs -> if e = x then Just acc else locate xs e (acc+1)
  | [] -> Nothing
  end
let rec drive (bound : nat) (f : 'a -> 'a) (x : 'a) : 'a =
  match bound with
  | 0 -> x
  | n + 1 -> let y = f x in if y = x then x else drive n f y
  end"),
  ("use.lem", "open import Num Maybe List Basic_classes Client
instance (Eq bool)
  let (=) x y = true
end
val seek : forall 'a. Eq 'a => list 'a -> 'a -> maybe nat
let seek l e = locate l e 0
assert found : match seek [false] true with Just n -> true | Nothing -> false end
assert stopped : drive 1 (fun b -> false) true")]

private def edit (x y : String) := inputs.map fun (k, s) => (k, s.replace x y)

private def observe (ss : Elaboration.Sources) (answer : Bool) :=
  [Surface.Target.hol, .isabelle].all fun t =>
    ((Standard.linkSources t ss).toOption.map fun d => d.development.claims.map (·.run)) == some [answer, answer]

#guard observe inputs true
#guard observe (edit "(=) x y = true" "(=) x y = false") false

private def rejects (x y : String) :=
  [Surface.Target.hol, .isabelle].all fun t => !(Standard.linkSources t (edit x y)).isOk

#guard rejects "locate xs e" "locate l e"
#guard rejects "drive n f" "drive bound f"
#guard rejects "0 -> x" "0 -> drive bound f x"
#guard rejects "n + 1 ->" "n + 2 ->"
#guard rejects "Just acc" "Just true"
#guard rejects "let rec locate" "val locate : list nat -> nat -> bool -> bool\nlet rec locate"

end Silmaril.Logic.Lem.Recursion.Examples.Machine.Tests
