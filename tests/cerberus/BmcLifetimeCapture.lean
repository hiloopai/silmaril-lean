module

import Lean.Data.Json.FromToJson
import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs
meta import Lean.Data.Json.FromToJson
meta import Silmaril.Cerberus.Bmc.InitializedLifetime.Defs

/-! Check only the bounded Load 5 / Kill 4 trace. Replay, not this checker,
attests to its Z3 AST identities and common model. -/

open Lean Silmaril.Cerberus.Bmc

private abbrev Check := StateT (List String) (Except String)

private def require (ok : Bool) (why : String) : Check Unit :=
  unless ok do throw why

private def line (start : String) : Check String := do
  let l :: ls ← get | throw s!"missing {start}"
  require (l.startsWith start) s!"expected {start}"
  set ls
  return (l.drop start.length).toString

private def exactLine (text : String) : Check Unit := do
  let tail ← line text
  require tail.isEmpty s!"trailing text after {text}"

private def quoted (start : String) : Check String := do
  let s ← line start
  match (Json.parse s).bind Json.getStr? with
  | .ok x => pure x
  | .error _ => throw s!"expected quoted term for {start}"

private def term (name : String) : Check String := quoted s!"LIFETIME term 5 4 {name} "
private def model (name : String) : Check String := quoted s!"LIFETIME preblock-model 5 4 {name} "

private def tokens (s : String) : List String :=
  ((s.replace "(" " ( ").replace ")" " ) ").splitToList Char.isWhitespace |>.filter (!·.isEmpty)

private def shape (got expected why : String) : Check Unit :=
  require (tokens got == tokens expected) why

private def boolValue (name : String) : Check Bool := do
  match ← model name with
  | "true" => return true
  | "false" => return false
  | _ => throw s!"missing Boolean for {name}"

private def pointer (name : String) : Check InitializedPointers.ObjectFields := do
  let ["(", "ptr_pnvi", prov, "(", "addr_pnvi", addr, ")", ")"] := tokens (← model name)
    | throw s!"expected allocated PNVI operand for {name}"
  let some p := prov.toNat? | throw "invalid provenance numeral"
  let some a := addr.toNat? | throw "invalid address numeral"
  return ⟨p, ⟨a⟩⟩

private def checkTrace : Check Unit := do
  exactLine "cerberus-pin b3e11ea334e95359907d4abf9194f0e7fedc6c6a"
  exactLine "LIFETIME initialise slot=0 load=5 kill=4"
  let load ← term "event.load"
  let kill ← term "event.kill"
  require (load == "|#E_5|" && kill == "|#E_4|") "wrong ordered event pair"
  let g1 ← term "guard.load"
  let g2 ← term "guard.kill"
  shape g1 s!"(guard!115 {load})" "load guard attachment"
  shape g2 s!"(guard!115 {kill})" "Kill guard attachment"
  let lp ← term "pointer.load"
  let kp ← term "pointer.kill"
  require (lp == "_490_509!86" && kp == "_486_502!79") "wrong pointer operands"
  let hb ← term "hb.forward"
  shape hb s!"(hb!98 {load} {kill})" "wrong forward HB endpoints"
  let prov ← term "provenance.intersection"
  shape prov s!"(or (= (get_prov {lp}) (get_prov {kp})))" "wrong provenance operands"
  shape (← term "vc")
    s!"(let ((a!1 (and {g1} {g2} (not (= {load} {kill})) (not {hb}) {prov}))) (not a!1))"
    "wrong ordered positive lifetime formula"
  require ((← model "event.load") == load && (← model "event.kill") == kill) "model event identity"
  let lg ← boolValue "guard.load"
  let kg ← boolValue "guard.kill"
  let lm ← pointer "pointer.load"
  let km ← pointer "pointer.kill"
  let before ← boolValue "hb.forward"
  let intersects ← boolValue "provenance.intersection"
  let actual ← boolValue "vc"
  require (InitializedLifetime.singletonIntersects lm km == intersects) "inconsistent model provenance bit"
  require (InitializedLifetime.pair 5 ⟨4, lg, kg, before⟩ lm km == actual) "inconsistent model VC bit"
  exactLine "LIFETIME tracked-assertion last-slot=1273 matches=true"
  require ((← quoted "LIFETIME installed-input slot=13 load=5 kill=4 tracker=") == "negated_vcs!143")
    "wrong tracker"
  require (← get).isEmpty "trailing trace lines"

private def check (s : String) : Except String Unit :=
  (checkTrace.run (s.trimAscii.toString.splitOn "\n")).map Prod.fst

private def fixture := include_str "fixtures/lifetime-load-kill-v1.trace"

private def rejects (s reason : String) : Bool :=
  match check s with
  | .error e => e == reason
  | .ok _ => false

#guard (check fixture).isOk
#guard rejects (fixture.replace "(and (guard!115 |#E_5|)\\n                (guard!115 |#E_4|)"
  "(and (guard!115 |#E_4|)\\n                (guard!115 |#E_5|)") "wrong ordered positive lifetime formula"
-- Swap the orientation in both the HB term and the positive VC, not just one copy.
#guard rejects (fixture.replace "(hb!98 |#E_5| |#E_4|)" "(hb!98 |#E_4| |#E_5|)")
  "wrong forward HB endpoints"
#guard rejects (fixture.replace "slot=13 load=5 kill=4" "slot=13 load=4 kill=5")
  "expected LIFETIME installed-input slot=13 load=5 kill=4 tracker="
#guard rejects (fixture.replace "provenance.intersection \"false\"" "provenance.intersection \"true\"")
  "inconsistent model provenance bit"
#guard rejects (fixture.replace "preblock-model 5 4 vc \"true\"" "preblock-model 5 4 vc \"false\"")
  "inconsistent model VC bit"

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: BmcLifetimeCapture.lean TRACE")
  match check (← IO.FS.readFile path) with
  | .ok () => IO.println "PASS ordered lifetime VC and pre-block model consistency (Load 5 / Kill 4)"
  | .error e => throw (IO.userError e)
