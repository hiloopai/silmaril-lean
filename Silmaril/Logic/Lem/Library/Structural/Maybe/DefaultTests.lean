module

import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
import Silmaril.Logic.Lem.Library.Structural.Maybe.Default
meta import Silmaril.Logic.Lem.Datatype.Adapter.Patterns
meta import Silmaril.Logic.Lem.Library.Structural.Maybe.Default

/-! # Checking the selected inline in the presence of imported definitions -/

namespace Silmaril.Logic.Lem.Library.Structural.Maybe.Default.Tests
open Elaboration

private def fn := "val id : forall 'a. 'a -> 'a
let id x = x"

private def mb := "open import Function
type maybe 'a =\x20
  | Nothing
  | Just of 'a
val maybe : forall 'a 'b. 'b -> ('a -> 'b) -> maybe 'a -> 'b
let maybe d f mb = match mb with\x20
  | Just a -> f a
  | Nothing -> d
end
val fromMaybe : forall 'a. 'a -> maybe 'a -> 'a
let fromMaybe d mb = match mb with
   | Just v  -> v
   | Nothing -> d
end
let inline {isabelle;hol} fromMaybe d = maybe d id"

private def client := "import Maybe
let hi (x : bool) = true
let lo (x : bool) = false
assert have : Maybe.fromMaybe lo (Maybe.Just hi) false
assert absent : Maybe.fromMaybe lo Maybe.Nothing true"

private def run (t : Surface.Target) (m : String) : Check (List Bool) := do
  let fs ← parseSources [("maybe.lem", m), ("client.lem", client), ("function.lem", fn)]
  (Datatype.Adapter.prepare t .unit fs).bind fun p =>
    let a : Adapter (Directives.Linker.rules t) p.types := fun _ i => Directives.Linker.hooks i verify
    (linkFilesWith _ _ ((p.withPatterns t).combine a rfl).hooks fs).map fun d => d.claims.map Claim.run

private def rejected (t : Surface.Target) (m : String) : Bool :=
  match run t m with
  | .error e => e.span.start.file == "maybe.lem" && e.message == "no checked equation for target representation"
  | .ok _ => false

#guard [Surface.Target.hol, .isabelle].all fun t =>
  (run t mb).toOption == some [true, false] &&
    rejected t (mb.replace "-> f a" "-> d") &&
    rejected t (mb.replace "Just v  -> v" "Just v  -> d") &&
    rejected t (mb.replace "maybe d id" "maybe d (fun v -> d)") &&
    !(run t (mb.replace "open import Function" "import Function")).isOk

end Silmaril.Logic.Lem.Library.Structural.Maybe.Default.Tests
