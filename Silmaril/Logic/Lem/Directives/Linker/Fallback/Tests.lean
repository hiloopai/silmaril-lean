module

public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Elaboration.Defs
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

private def run (t : Surface.Target) (text : String) (lib := library) : Check (List Bool) := do
  let fs ← parseSources [("a.lem", lib), ("b.lem", text)]
  let base := (Unavailable.adapter t .unit).combine (Linker.adapter t .unit) rfl
  let hooks := ((Fallback.adapter t .unit fs).combine base rfl).hooks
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

end Silmaril.Logic.Lem.Directives.Linker.Fallback.Tests
