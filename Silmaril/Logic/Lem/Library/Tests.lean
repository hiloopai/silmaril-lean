module

public import Silmaril.Logic.Lem.Library.Boolean.Thms
public import Silmaril.Logic.Lem.Library.Scalar.Thms
meta import Silmaril.Logic.Lem.Library.Boolean.Defs
meta import Silmaril.Logic.Lem.Library.Scalar.Defs

/-! # Offline regressions for source equations and typed primitive resolution -/

namespace Silmaril.Logic.Lem.Library.Tests
open Core Elaboration

-- A small independently written source. The upstream replay uses the entire original file.
private def source := "
val not : bool -> bool
let not a = match a with false -> true | true -> false end
val (&&) [`and`] : bool -> bool -> bool
let (&&) a b = if a then b else false
val (||) [`or`] : bool -> bool -> bool
let (||) a b = if a then true else b
val (-->) [`imp`] : bool -> bool -> bool
let (-->) a b = match (a,b) with (true,false) -> false | _ -> true end
val (<->) [`equiv`] : bool -> bool -> bool
let (<->) a b = if a then b else not b
val xor : bool -> bool -> bool
let inline xor a b = not (a <-> b)
assert deliberate : false"

private def imports (t : Surface.Target) (s := source) (file := "bool.lem") : Bool :=
  match Surface.parseFileNamed file s with
  | .error _ => false
  | .ok f => (Boolean.load t f).isOk

#guard imports .hol && imports .isabelle
#guard !imports .ocaml && !imports .hol source "other.lem"

-- Each mutation must still parse. Reject noncoverage, shadowed rows, permuted
-- inputs, recursive or unavailable names, wrong signatures, and forged aliases.
private def rejects (before after : String) : Bool :=
  let s := source.replace before after
  s != source && (Surface.parseFileNamed "bool.lem" s).isOk && !imports .hol s

#guard rejects "| true -> false" ""
#guard rejects "false -> true" "_ -> true"
#guard rejects "match (a,b)" "match (b,a)"
#guard rejects "not (a <-> b)" "xor a b"
#guard rejects "if a then b else false" "a || b"
#guard rejects "not : bool -> bool" "not : nat -> bool"
#guard rejects "`equiv`" "`equality`"
#guard rejects "let not" "let {isabelle} not"
#guard rejects "let not a = match a with false -> true | true -> false end"
  "declare hol target_rep function not = `~`"

/-- Run an ordinary dependent development over the checked import. No ambient names. -/
@[expose] public def client (t : Surface.Target) (f : Surface.File) : Check (List Bool) :=
  (Boolean.load t f).bind fun b =>
    (parseSources [
      ("use.lem", "open import Facade assert good : true && not false assert bad : imp true false"),
      ("facade.lem", "include import Bool")
    ]).bind fun fs =>
      (build t b.registry Boolean.world fs.length fs).map fun dev => dev.claims.map (@Claim.value _ TypeModel.unit)

#guard ((Surface.parseFileNamed "bool.lem" source).bind (client .hol)).toOption == some [true, false]

open Scalar

#guard externals.length == 37 && (externals.map External.key).eraseDups.length == 37
#guard externals.all fun e => ((lookup e.key e.scheme).map Subtype.val) == some e
#guard (lookup ["Num", "intAdd"] (External.arithmetic .integer .add).scheme).isNone
#guard (lookup ["Num.intAdd"] (External.arithmetic .int .add).scheme).isNone
#guard (lookup ["Num", "+"] (External.arithmetic .int .add).scheme).isNone

private def lit (v : Surface.Literal) := literal? (Fin.elim0 : Ctx 0 0) v
#guard (lit (.char "" 255)).isSome && (lit (.char "" 256)).isNone
#guard (lit (.num "5" 5)).isNone
#guard (lit .unit).isSome && (lit (.bit true)).isSome

private def byteLength (s : String) : Option Nat := do
  let ⟨_, term⟩ ← lit (.str s s)
  let f := External.stringLength.term (Γ := (Fin.elim0 : Ctx 0 0))
  let result ← (Linked.app f.erase term.erase).check Fin.elim0 .nat
  letI := types TypeModel.unit
  return result.value (model TypeModel.unit) Fin.elim0

#guard byteLength "é" == some 2

end Silmaril.Logic.Lem.Library.Tests
