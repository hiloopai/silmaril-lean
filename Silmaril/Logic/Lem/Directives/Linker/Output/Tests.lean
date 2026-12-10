module

public import Silmaril.Logic.Lem.Directives.Linker.Output.Check
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Elaboration.Defs
meta import Silmaril.Logic.Lem.Directives.Linker.Output.Check
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Presentation across module aliases, imports and a typed continuation -/

namespace Silmaril.Logic.Lem.Directives.Linker.Output.Tests
open Elaboration

private def link (t : Surface.Target) (ss : Sources) :=
  linkSourcesWith (rules t) Core.TypeModel.unit (adapter t Core.TypeModel.unit).hooks ss

private def base := ("bool.lem", "declare {isabelle;hol;ocaml;coq} rename module = lem_bool
  module N = struct
    val f [`first`] : bool
    let f = true
    declare compile_message f = \"earlier\"
    declare termination_argument f = manual
    let unused = false
    declare compile_message unused = \"unused\"
  end")

private def client := ("client.lem", "import Bool module Q = Bool.N
  declare rename module Q = XYZinner
  declare {hol} ascii_rep function Q.first = `screen`
  declare rename function Q.first = value
  declare {hol} compile_message Q.first = \"latest\"
  declare {hol} termination_argument Q.f = automatic
  assert canonical : Q.f")

private def inspect (t : Surface.Target) (outer inner spelling msg : String) (auto : Bool) : Bool := Id.run do
  let .ok seed := link t [base] | return false
  let .ok fs := parseSources [client] | return false
  let .ok b := linkAfter (adapter t Core.TypeModel.unit).hooks seed.development fs | return false
  let .ok rows := ofBuild b | return false
  let h := rows.val
  let key := ["Bool", "N", "f"]
  let sym : Subject := ⟨.function, key⟩
  return b.claims.map (·.run) == [true] &&
    identifier h t sym true == some ⟨[outer, inner, spelling], true⟩ &&
    identifier h t sym false == some ⟨[outer, inner, "value"], false⟩ &&
    openName h t ["Bool"] == some (if t == .hol then outer ++ "Theory" else outer) &&
    (read h sym).automatic == some auto &&
    warnings h [key, ["Client", "first"], key] == [(key, msg)] &&
    warnings h [] == [] && (b.world.lookup [outer, inner, "value"]).isNone

#guard inspect .hol "lem_bool" "xyzinner" "screen" "latest" true
#guard inspect .isabelle "Lem_bool" "XYZinner" "first" "earlier" false

-- A spelling for an explicitly unavailable value still has a presentation.
private def missing := ("m.lem", "val f [`first`] : bool -> bool
  declare ascii_rep function first = `second`
  declare hol target_rep function second = ;;
  let {isabelle} f x = x")

private def showMissing := ("client.lem", "import M
  declare ascii_rep function M.second = `third`
  declare {hol} ascii_rep function third = `screen`
  declare rename function M.f = value
  declare compile_message third = \"warning\"
  declare termination_argument M.first = manual")

private def testMissing (t : Surface.Target) : Check Bool := do
  let a := (Unavailable.adapter t .unit).combine (Linker.adapter t .unit) rfl
  (linkSourcesWith _ .unit a.hooks [missing, showMissing]).bind fun seed => do
    let b := seed.development
    let k := ["M", "f"]
    let sym : Subject := ⟨.function, k⟩
    let ns := publicNames b.exports
    let p : Surface.Path := ⟨⟨default, "Client"⟩, [⟨default, "third"⟩]⟩
    let h ← ofBuild b
    let hol := t == .hol
    let use ← parseSources [("use.lem", "import Client assert used : Client.third true")]
    let valid := match linkAfter a.hooks b use with
      | .error e => hol && e.message.contains "unavailable"
      | .ok d => !hol && d.claims.map (·.run) == [true]
    return valid && (ns.unavailableAt k).isSome == hol && (b.world.lookup k).isNone == hol &&
      (!hol || (b.world.inlineAt k).isNone) && locked t ns p k == hol && !marked t ns p k &&
      (read h.val sym).ascii == some (if hol then "screen" else "third") &&
      (read h.val sym).renamed == some "value" && (read h.val sym).automatic == some false &&
      warnings h.val [k] == [(k, "warning")]

#guard (testMissing .hol).toOption == some true
#guard (testMissing .isabelle).toOption == some true

-- The plain linker schedules no job for the val.
#guard match linkSources .hol [("m.lem", "val f [`alias`] : bool let f = true assert p : alias")] with
  | .error _ => false
  | .ok r => (ofBuild r.development).toOption.any fun h =>
    (read h.val ⟨.function, ["M", "f"]⟩).ascii == some "alias"

-- The two spelled methods of Basic_classes.Eq.
#guard (parseSources [("basic_classes.lem", "class ( Eq 'a )
  val (=) [`isEqual`] : 'a -> 'a -> bool
  val (<>) [`isInequal`] : 'a -> 'a -> bool
end")]).toOption.map spellings ==
    some [(["Basic_classes", "="], "isEqual"), (["Basic_classes", "<>"], "isInequal")]

-- Neither client sees the other's lexical annotations. Full readback must reject the conflict.
#guard match link .hol [("m.lem", "let x = true"),
    ("a.lem", "import M declare rename module M = A"),
    ("b.lem", "import M declare rename module M = B")] with
  | .error _ => false
  | .ok r => match ofBuild r.development with
    | .error e => e.message == "duplicate output module rename"
    | .ok _ => false

#guard moduleName .hol "ABC-dE" == "abc_dE"
#guard moduleName .coq "ABC-dE" == "abc-dE"
#guard moduleName .isabelle "ABC-dE" == "ABC-dE"
#guard (identifier [] .hol ⟨.mod, []⟩ true).isNone

-- Distinct canonical module paths can have the same printed name.
#guard openName [] .hol ["A-B"] == openName [] .hol ["A_B"]

end Silmaril.Logic.Lem.Directives.Linker.Output.Tests
