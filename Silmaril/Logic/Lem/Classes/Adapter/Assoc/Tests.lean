module

import Silmaril.Logic.Lem.Classes.Adapter.Assoc.Defs
meta import Silmaril.Logic.Lem.Classes.Adapter.Assoc.Defs

/-! # Dictionary selection in an imported polymorphic lookup -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Assoc.Tests
open Elaboration

private def body := ((sources false).getLast?).map Prod.snd |>.getD ""
private def imports := "open import Caml_typedef Basic_classes Maybe"

-- The asymmetric method inspects its right operand. Two later
-- entries pass the test, with different payloads.
private def use := "
instance (Eq bool)
  let (=) x y = y
  let (<>) x y = x
end
assert hit : match list_assoc_option false [(false,true);(true,false);(true,true)] with
| Just false -> true
| _ -> false end"

private def tupleUse := "
instance forall 'a 'b. (Eq ('a * 'b))
  let (=) x y = false
  let (<>) x y = true
end
instance forall 'a 'b 'c. (Eq ('a * 'b * 'c))
  let (=) x y = true
  let (<>) x y = false
end
val nested : bool * (bool * bool)
let nested = (true,(true,true))
val flat : bool * bool * bool
let flat = (true,true,true)
assert hit : match list_assoc_option flat [(flat, true)] with
| Just b -> b
| _ -> false end
assert miss : match list_assoc_option nested [(nested, true)] with
| Nothing -> true
| _ -> false end"

private def run (t : Surface.Target) (definition client : String) :=
  (Standard.linkSources t ((sources false).dropLast ++
    [("caml_typedef.lem", definition), ("trial.lem", imports ++ client)])).map fun d =>
    let b := d.development
    let log := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let ctx := (inventory log (publicNames b.exports)).context
    let reqs := (ctx.qualified.lookup key).map fun q => q.needs.map fun g => (g.cls.path, g.param.val)
    (reqs, b.claims.map Claim.run)

private def signed (param : String) := body.replace "let rec"
  ("val list_assoc_option : forall 'a 'b. Eq " ++ param ++ " => 'b -> list ('b * 'a) -> maybe 'a\nlet rec")

-- The first parameter here is genuinely unused. Compare to the
-- explicitly quantified ordering printed by the reference compiler.
private def padded := body.replace "list_assoc_option x0" "list_assoc_option unused x0"
private def paddedUse := use.replace "list_assoc_option false" "list_assoc_option [true] false"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let need := fun i => some [(["Basic_classes", "Eq"], i)]
  (run t body use).toOption == some (need 0, [true]) &&
    (run t (body.replace "x0=x" "x=x0") use).toOption == some (need 0, [false]) &&
    (run t (signed "'b") use).toOption == some (need 1, [true]) &&
    (run t padded paddedUse).toOption == some (need 1, [true]) &&
    (run t body tupleUse).toOption == some (need 0, [true, true]) &&
    !(run t body (tupleUse.replace "[(flat, true)]" "[(nested, true)]")).isOk &&
    !(run t body (tupleUse.replace "[(nested, true)]" "[(flat, true)]")).isOk

-- The key parameter and the payload can specialize at different groups
-- with equal carriers. Check both result keys and the enclosing pair.
private def payload := tupleUse ++ "
val pair : maybe (bool * (bool * bool))
let pair = list_assoc_option flat [(flat,nested)]
val triple : maybe (bool * bool * bool)
let triple = list_assoc_option flat [(flat,flat)]"

#guard [Surface.Target.hol, .isabelle].all fun t =>
  [body, signed "'b"].all fun d =>
    (run t d payload).isOk &&
      !(run t d (payload.replace "[(flat,nested)]" "[(flat,flat)]")).isOk &&
      !(run t d (payload.replace "[(flat,flat)]" "[(flat,nested)]")).isOk &&
      !(run t d (payload.replace "[(flat,flat)]" "[(flat,true,true,true)]")).isOk

-- Missing evidence for an ambiguous template, and an incompatible
-- explicit declaration for a clear one, must both stop recovery.
private def unbound : Scope := {path := ["Caml_typedef"], visible := .mk [] [] []}
private def ambiguous : Core.Scheme := ⟨0, .prod .bool (.prod .bool .bool)⟩
private def incompatible := unbound.specify "list_assoc_option" none ⟨[], .bool⟩ none
  (some ⟨⟨0, .bool⟩, TupleShape.ofClear _ rfl⟩)

example : (Shape.qualifiedKey unbound.visible key ambiguous).isNone := by decide +kernel
example : (Shape.qualifiedKey incompatible.visible key signature.plain).isNone := by decide +kernel

private def rejected := [
  signed "'a",
  body.replace "(x,y)" "(x,x)",
  body.replace "else list_assoc_option x0 xys'" "else list_assoc_option x0 xys",
  body.replace "x0=x" "x0=unknown"]

#guard [Surface.Target.hol, .isabelle].all fun t =>
  rejected.all (fun bad => !(run t bad "").isOk) &&
    !(run t body "\nlet result = list_assoc_option true [(true,false)]").isOk

end Silmaril.Logic.Lem.Classes.Adapter.Assoc.Tests
