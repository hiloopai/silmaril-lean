module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs

/-! # Structured formals in unsigned qualified definitions -/

namespace Silmaril.Logic.Lem.Classes.Adapter.Structured.Tests
open Elaboration

private def methods := "
class (Z 'a) val yes : 'a -> bool end
instance (Z bool) let yes x = x end
class (A 'a) val no : 'a -> bool end
instance (A bool) let no x = if x then false else true end
val probe : forall 'a. Z 'a, A 'a => ('a * 'a) -> bool
let probe (x,y) = if yes x then no y else false
"

private def body := "import Methods
let select (unused,_,(x,y)) = Methods.probe (x,y)"

private def use := "open import Test
assert hit : select (true,[true],(true,false))
assert miss : select ([true],false,(false,true))"

private def run (t : Surface.Target) (decl client : String) :=
  (Standard.linkSources t [("methods.lem", methods), ("test.lem", decl), ("use.lem", client)]).map fun d =>
    let b := d.development
    let log := d.prepared.classes.readNotes (w := b.world) b.files.extension.rules_eq
    let ctx := (inventory log (publicNames b.exports)).context
    let k := ["Test", "select"]
    let qual := ctx.qualified.lookup k
    let needs := qual.map fun q => q.needs.map fun g => (g.cls.path, g.param.val)
    let shape := (ctx.inferred.lookup k).map fun x => Core.Scheme.mk x.scheme.arity x.key.val
    (qual.map (·.plain), shape, needs, b.claims.map Claim.run)

-- The first two parameters vary independently. Both constraints are
-- on the third. Dictionary types coincide and probe takes them in
-- the opposite order, so swapping implementations changes the results.
private def flat := body.replace "(unused,_,(x,y))" "(unused,_,x,y)"
private def flatUse := (use.replace "(true,false))" "true,false)").replace "(false,true))" "false,true)"

private def shape (four : Bool) : Core.Scheme :=
  let c := Core.Ty.param (2 : Fin 3)
  let parts := if four then [.param 0, .param 1, c, c] else [.param 0, .param 1, .prod c c]
  ⟨3, .arr (TupleShape.tuple parts) .bool⟩

private def plain : Core.Scheme := ⟨3, .arr (.prod (.param 0) (.prod (.param 1) (.prod (.param 2) (.param 2)))) .bool⟩

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let needs : List (Key × Nat) := [(["Methods", "A"], 2), (["Methods", "Z"], 2)]
  (run t body use).toOption == some (some plain, some (shape false), some needs, [true, false]) &&
    (run t flat flatUse).toOption == some (some plain, some (shape true), some needs, [true, false]) &&
    !(run t body flatUse).isOk && !(run t flat use).isOk

-- Constructor names, new pattern variables and restricted binders
-- retain their own scopes. A variable can shadow a class method.
private def observed (t : Surface.Target) (defn expr : String) :=
  (run t ("open import Methods " ++ defn) ("open import Test assert hit : " ++ expr)).toOption.map (·.2.2)

#guard [Surface.Target.hol, .isabelle].all fun t =>
  let one := fun i => some [(["Methods", "Z"], i)]
  observed t "let select (yes,_) = yes" "select (false,[true])" == some (some [], [false]) &&
    observed t "let select a (x,_) = yes x" "select [true] (false,true)" == some (one 1, [false]) &&
    observed t "let select (_,xs) = forall (x MEM xs). yes x" "select (true,[false])" == some (one 1, [false]) &&
    observed t "type token = | Token let select (Token,x) = yes x" "select (Token,true)" == some (one 0, [true]) &&
    observed t "type box 'a = Box of 'a let select (Box x) = yes x" "select (Box true)" == some (one 0, [true])

private def invalid := [
  body.replace "unused" "x",
  body.replace "(x,y)) =" "(x,z)) =",
  "open import Methods let select (unused,_,x) = yes (x x)",
  "open import Methods let select (x,_) = yes []"]

-- A signature proposal cannot supply a missing instance or turn a
-- non-exhaustive cons with a string test into a total parameter.
#guard [Surface.Target.hol, .isabelle].all fun t =>
  invalid.all (fun bad => !(run t bad "import Test").isOk) &&
    !(run t body (use.replace "(true,false)" "([true],[false])")).isOk &&
    match run t "open import Methods let select (unused,_,(\"hb\",hb)::_) = probe hb" "import Test" with
    | .ok _ => false
    | .error e => e.message == "pattern coverage unproved"

end Silmaril.Logic.Lem.Classes.Adapter.Structured.Tests
