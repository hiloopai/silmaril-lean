module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
import Silmaril.Logic.Lem.Directives.Linker.Fallback.Standard
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
meta import Silmaril.Logic.Lem.Elaboration.Defs

/-! # Selection at a pending value with a polymorphic unavailable default -/

namespace Silmaril.Logic.Lem.Directives.Linker.Fallback.Tests
open Elaboration

private def library := "val missing : forall 'a. 'a -> 'a -> bool
  declare ascii_rep function missing = `alias`
  declare hol target_rep function alias =
  declare isabelle target_rep function missing ="

private def start := "import A
  val keep : bool -> bool -> bool
  let inline keep = A.alias\n"

private def chosen := "let inline {hol;isabelle} keep x y = x"

private def policy (t : Surface.Target) :=
  ((Fallback.adapter t .unit).combine
    ((Unavailable.adapter t .unit).combine (Linker.adapter t .unit) rfl) rfl).hooks

private def run (t : Surface.Target) (text : String) (lib := library) : Check (List Bool) := do
  let fs ← parseSources [("a.lem", lib), ("b.lem", text)]
  let hooks := policy t
  (linkFilesWith _ .unit hooks fs).bind fun b => do
    let more ← parseSources [("use.lem", "open import B
       let partial x = keep x
       assert p : partial true false
       assert q : partial false true")]
    (linkAfter hooks b more).map fun c => c.claims.map (·.run)

#guard (run .hol (start ++ chosen)).toOption == some [true, false]
#guard (run .isabelle (start ++ chosen)).toOption == some [true, false]
#guard !(run .hol start).isOk
#guard !(run .hol (start ++ "let inline {isabelle} keep x y = x")).isOk
#guard !(run .hol (start ++ "let inline {hol} other x y = x")).isOk
#guard !(run .hol (start ++ "let inline keep x y = x")).isOk
#guard !(run .hol (start ++ "let intervening = true\n" ++ chosen)).isOk
#guard !(run .hol (start ++ "let inline {hol} keep x y = A.alias x y")).isOk
#guard !(run .hol (start ++ "let inline {hol} keep x y = (x, y)")).isOk
#guard !(run .hol (start ++ chosen) "val alias : bool declare hol target_rep function alias =").isOk

-- Implemented defaults still require agreement with the selected body.
#guard match run .hol (start ++ chosen) "let alias x y = y" with
  | .error e => e.message.contains "no checked equation"
  | .ok _ => false

-- Duplicate the *located* default, making its syntax and spans identical.
-- Only the second occurrence precedes the override.
private def repeated : Check Bool := do
  let [a, b] ← parseSources [("a.lem", library), ("b.lem", start ++ chosen)] | return false
  let [i, v, d, e] := b.decls | return false
  let some f := bare? d.val | return false
  let bad := {b with decls := [i, v, d, d, e]}
  return (following .hol f.val [d, e]).isSome && (following .hol f.val [d, d, e]).isNone &&
    !(linkFilesWith _ .unit (policy .hol) [a, bad]).isOk

#guard repeated.toOption == some true

-- Replay the selection inside a module in a *later* file. The original
-- link has no access to this file. A second client uses the exported name.
open Shallow

private def dep := lem_files% [
  "a.lem" => "val missing : forall 'a. 'a -> 'a -> bool
              declare ascii_rep function missing = `alias`
              declare hol target_rep function alias ="]
private def imports := lem_link% dep with _ Core.TypeModel.unit (policy .hol)
private def clients := lem_files% [
  "b.lem" => "import A
              module N = struct
                val keep : bool -> bool -> bool
                let inline keep = A.alias
                let inline {hol} keep x y = x
              end",
  "c.lem" => "import B
              assert p : B.N.keep true false
              assert q : B.N.keep false true"]
private def linked := lem_after% imports clients (policy .hol)

example : linked.development.world.vacant ["A", "missing"] = true := by lem_rfl
example : (linked.development.world.inlineAt ["B", "N", "keep"]).isSome = true := by lem_rfl
example : linked.development.claims.map (·.run) = [true, false] := by lem_rfl

private def standard := lem_resume% (lem_standard% dep .hol) clients

example : Nonempty (Certificate standard ["B", "N", "keep"]) :=
  ⟨(certificate? standard ["B", "N", "keep"]).get (by lem_rfl)⟩

example : (certificate? standard ["A", "missing"]).isSome = false := by lem_rfl

-- Both implementations exist and agree. The first job publishes a
-- value, so it cannot be certified as a deferred unavailable default.
private def implemented := lem_files% ["a.lem" => "let x = true
    val y : bool
    let inline y = x
    let inline {hol} y = x"]
private def actual := lem_standard% implemented .hol
example : (certificate? actual ["A", "y"]).isSome = false := by lem_rfl

end Silmaril.Logic.Lem.Directives.Linker.Fallback.Tests
