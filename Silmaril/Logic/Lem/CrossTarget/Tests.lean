module

public import Silmaril.Logic.Lem.CrossTarget.Examples.Defs
meta import Silmaril.Logic.Lem.CrossTarget.Examples.Defs

/-! # Joint checking of the original source and discriminating differential cases -/

namespace Silmaril.Logic.Lem.CrossTarget.Tests
open Elaboration (Sources Key)

private def sample (s : String) : Sources := [("sample.lem", s)]

private def fresh := "let {hol} flag = true let {isabelle} flag = false assert probe : flag"
private def privateUse := "let {hol} flag = true assert {hol} p : flag"
private def early := "val flag : bool let {hol} flag = true assert p : flag let {isabelle} flag = false"
private def shadow := "module A = struct let flag = true end open A let {hol} flag = false assert p : flag"
private def conflict := "let {hol} flag = true let {isabelle} flag x = x"
private def overlap := "val flag : bool let {hol;ocaml} flag = true let {isabelle;ocaml} flag = false"
private def locked := "val flag : bool
  let inline {hol;ocaml} flag = true let inline {isabelle;ocaml} flag = false"
private def unseen := "let inline {ocaml} flag = z"
private def omitted := "let {ocaml} y = z"
private def tuple := "let {hol} x = (true, true, false) let {isabelle} x = (true, (true, false))"
private def aliasChoice (target : String) :=
  "val (++) [`append`] : bool -> bool -> bool
   let inline {hol;ocaml} append x y = x
   let {" ++ target ++ "} (++) x y = y
   assert a : true ++ false"
private def viaAlias := "val (++) [`append`] : bool -> bool -> bool let append x y = x assert a : true ++ false"
private def override (body : String) :=
  "let flag = true let inline {isabelle} flag = " ++ body ++ " assert p : flag"
private def reverse := "let inline {isabelle} flag = true let flag = true"
private def unused := "val flag : bool let {hol} flag = true"
private def spellings := "val flag : bool
  declare ascii_rep function flag = `another`
  declare {hol} ascii_rep function flag = `printed`
  let {hol} flag = true let {isabelle} flag = false assert p : another"

private def modules : Sources := [
  ("client.lem", "include import Branch module Pick = A assert p : Pick.flag"),
  ("branch.lem", "module A = struct
    val flag : bool let {hol} flag = true let {isabelle} flag = false
    end module B = struct let flag = true end")]

/-- Run each batch through one simultaneous upstream `-hol -isa` invocation.
An empty diagnostic means that the reference must accept the input. -/
public def cases : List (Sources × String) := [
  (Examples.sources, ""), (modules, ""), (sample fresh, ""), (sample privateUse, ""), (sample unused, ""),
  (sample (aliasChoice "isabelle"), ""), (sample viaAlias, ""), (sample spellings, ""),
  (sample (override "true"), ""), (sample (override "false"), ""),
  (sample reverse, "already defined for targets: isabelle"),
  (sample early, "unbound variable for targets {isabelle}"),
  (sample shadow, "unbound variable for targets {isabelle}"),
  (sample omitted, "unbound variable: z"),
  (sample locked, "ocaml target representation"),
  (sample unseen, "unbound variable: z"),
  (sample overlap, "already defined for targets: ocaml"),
  (sample (aliasChoice "isabelle;ocaml"), "already defined for targets: ocaml"),
  (sample conflict, "type mismatch: applying val specification"),
  (sample tuple, "type mismatch: applying val specification")]

private def values (ss : Sources) : Option (List Bool × List Bool) :=
  (linkSources ss).toOption.map fun d =>
    ((observations d.hol).map Prod.snd, (observations d.isa).map Prod.snd)

private def rejects (src reason : String) (manual := false) : Bool :=
  match linkSources (sample src) manual with
  | .error d => d.span.start.file == "sample.lem" && d.message.contains reason
  | .ok _ => false

-- All of these would pass a pair of separate checks.
#guard [conflict, overlap, locked, unseen, omitted, tuple, aliasChoice "isabelle;ocaml"].all fun text =>
  (Standard.linkSources .hol (sample text)).isOk && (Standard.linkSources .isabelle (sample text)).isOk
#guard rejects conflict "incompatible"
#guard rejects overlap "ocaml"
#guard rejects locked "ocaml"
#guard rejects unseen "neither target installs"
#guard rejects (aliasChoice "isabelle;ocaml") "ocaml"
#guard rejects omitted "selected by neither"
#guard rejects tuple "tuple arity"

#guard values (sample fresh) == some ([true], [false])
#guard rejects fresh "preceding val" true
#guard values (sample privateUse) == some ([true], [])
#guard rejects early "Isabelle/HOL"
#guard rejects shadow "Isabelle/HOL"
#guard values (sample (override "true")) == some ([true], [true])
#guard rejects (override "false") "equation"
#guard rejects reverse "duplicate"
#guard values (sample (aliasChoice "isabelle")) == some ([true], [false])
#guard values (sample viaAlias) == some ([true], [true])
#guard values modules == some ([true], [false])

private def lookup (ss : Sources) (name : Key) : Option Key :=
  match linkSources ss with
  | .error _ => none
  | .ok d => (d.require name).toOption.map Shared.key

#guard lookup modules ["Client", "Pick", "flag"] == some ["Branch", "A", "flag"]
#guard lookup modules ["Client", "B", "flag"] == some ["Branch", "B", "flag"]
#guard lookup (sample spellings) ["Sample", "another"] == some ["Sample", "flag"]
#guard (lookup (sample spellings) ["Sample", "printed"]).isNone
#guard (lookup (sample privateUse) ["Sample", "flag"]).isNone

-- Identical types and the same requested spelling cannot hide different owners.
private def swapped : Bool :=
  match linkSources modules with
  | .error _ => false
  | .ok d =>
    let ns (m : String) := Elaboration.Namespace.mk [] [("flag", ["Branch", m, "flag"])] []
    !sameScope (ns "A") (ns "B") &&
      !(require (world d.hol) (world d.isa) (ns "A") (ns "B") ["flag"]).isOk

#guard swapped

private def family := sample "val pick : forall ''n. ''n >= 1 => vector bool ''n -> bool
  let {hol} pick v = v.[0] let ~{hol} pick v = false assert ok : pick [|true|]"

#guard values family == some ([true], [false])
#guard match linkSources family true with
  | .error _ => false
  | .ok d => match d.require ["Sample", "pick"] with
    | .ok r => match r.sig with
      | .family s => s.lengths == 1 && s.scheme.ranges.length == 1
      | _ => false
    | .error _ => false

-- Two pattern equations in one recursive group introduce one function.
#guard values (sample "val all : list bool -> bool
  let rec all [] = true and all (x :: xs) = if x then all xs else false
  assert p : all [true]") == some ([true], [true])

end Silmaril.Logic.Lem.CrossTarget.Tests
