module

import all Silmaril.Logic.Lem.Shallow.Standard
import Silmaril.Logic.Lem.Library.Structural.Either.Defs
meta import Silmaril.Logic.Lem.Library.Structural.Either.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Mixed application hints in an imported scope on both targets -/

namespace Silmaril.Logic.Lem.Library.Structural.ApplicationTests
open Elaboration

private def operations := "class (Eq 'a)
  val (=) : 'a -> 'a -> bool
end
instance (Eq bool)
  let (=) x y = if x then y else if y then false else true
end
type maybe 'a = Nothing | Just of 'a
instance forall 'a. Eq 'a => (Eq (maybe 'a))
  let (=) x y = match (x,y) with
    | (Nothing, Nothing) -> true
    | (Just a, Just b) -> a = b
    | _ -> false
  end
end
val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with
  | Just a -> f a
  | Nothing -> d
end
val bind : forall 'a 'b. maybe 'a -> ('a -> maybe 'b) -> maybe 'b
let bind mb f = maybe Nothing f mb
val const : forall 'a 'b. 'a -> 'b -> 'a
let inline const x y = x
val comb : forall 'a 'b 'c. ('b -> 'c) -> ('a -> 'b) -> ('a -> 'c)
let comb f g = (fun x -> f (g x))
let neg (x : bool) = if x then false else true"

private def client := "open import Operations
assert bind_4: (bind (Just false) (fun b -> (Nothing : maybe bool)) = Nothing)
assert keep: (const (true:bool)) false = true
assert drop: (const (false:bool)) true = true
assert scope: (bind (Just false) (fun b -> (Just b : maybe bool)) = Just true)
assert comp: comb (fun (x:bool) -> x = false) neg true = true"

private def run (t : Surface.Target) (s : String) : Check (List Bool) :=
  (Standard.linkSources t [("operations.lem", operations), ("client.lem", s)]).map
    fun d => d.development.claims.map Claim.run

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t client).toOption == some [true, true, false, false, true] &&
    !(run t (client.replace "Nothing : maybe bool" "false : maybe bool")).isOk &&
    !(run t (client.replace "fun b -> (Nothing" "fun (b : list bool) -> (Nothing")).isOk &&
    !(run t (client.replace "Just b :" "Just z :")).isOk &&
    !(run t (client.replace "(true:bool)) false" "(true:bool)) Nothing")).isOk

open scoped Shallow

private def higher := lem_files% ["client.lem" => "open import Either
let call (f : bool -> bool) = f true
let ignore (b : bool) = false
assert yes: either call ignore (Left (fun b -> b))
assert no: either call ignore (Right true)"]

-- Link the certified Either declarations at distinct payload types.
-- Inspect the names in the kernel and the two return values in the evaluator.
private def inputs := Either.Source.files.val ++ higher.val

set_option maxRecDepth 65536 in
example (t : Surface.Target) (on : t = .hol ∨ t = .isabelle) :
    (Standard.linkFiles t inputs).toOption.map (fun p => p.snd.claims.map (·.key)) =
      some [["Client", "yes"], ["Client", "no"]] := by
  rcases on with rfl | rfl <;> lem_rfl

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (Standard.linkFiles t inputs).toOption.map (fun p => p.snd.claims.map Claim.run) == some [true, false]

end Silmaril.Logic.Lem.Library.Structural.ApplicationTests
