module

/-! This checker checks the reported association and equality classes, not the
observer's access to the real Z3 context. The live overlay calls `Expr.equal`.
Run the typed and installed-VC checks separately on the same replay bundle. -/

namespace CerberusLifetimeJoin

private def require (ok : Bool) (why : String) : Except String Unit :=
  unless ok do throw why

private def decimal (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "invalid decimal"
  require (s == toString n) "noncanonical decimal"
  return n

/-- `row` lists the source annotation and SSA symbol number; three action IDs
(translation, emission, candidate); the thread; then the pointer and Event
identity classes. The Event columns are map, guard, and ordered HB argument. -/
private def row (line role : String) (uid key aid : Nat) : Except String (Nat × Nat) := do
  let ["LIFETIME_JOIN", actualRole, sUid, sKey, trans, emit, candidate, tid,
      ptrZ3, ptrEmit, ptrLeaf, eventMap, eventGuard, eventHb] := line.splitOn " "
    | throw "malformed identity row"
  require (actualRole == role && (← decimal sUid) == uid && (← decimal sKey) == key) "wrong source association"
  require ((← decimal trans) == aid && (← decimal emit) == aid && (← decimal candidate) == aid &&
    (← decimal tid) == 0) "wrong action association"
  let ptr ← decimal ptrZ3
  let event ← decimal eventMap
  require (ptr == (← decimal ptrEmit) && ptr == (← decimal ptrLeaf)) "pointer identity mismatch"
  require (event == (← decimal eventGuard) && event == (← decimal eventHb)) "Event identity mismatch"
  return (ptr, event)

private def check (text : String) : Except String Unit := do
  let [pin, l, k, controls] := text.trimAscii.toString.splitOn "\n" | throw "wrong receipt length"
  require (pin == "cerberus-pin b3e11ea334e95359907d4abf9194f0e7fedc6c6a") "wrong pin"
  let (lp, le) ← row l "load" 219 509 5
  let (kp, ke) ← row k "kill" 209 502 4
  require (lp != kp && le != ke) "collapsed endpoint identity"
  require (controls == "LIFETIME_JOIN slot 0 swapped-source=true swapped-event=true wrong-pointer=true")
    "wrong candidate slot or missing live controls"

private def fixture := include_str "fixtures/lifetime-load-kill-join-v1.trace"

private def rejects (text reason : String) : Bool :=
  match check text with
  | .error e => e == reason
  | .ok _ => false

#guard (check fixture).isOk
#guard rejects (fixture.replace "load 219 509" "load 209 502") "wrong source association"
#guard rejects (fixture.replace "5 5 5 0" "5 5 4 0") "wrong action association"
#guard rejects (fixture.replace "189 189 189" "189 189 199") "pointer identity mismatch"
#guard rejects (fixture.replace "531 531 531" "531 531 534") "Event identity mismatch"
#guard rejects (fixture.replace "swapped-event=true" "swapped-event=false")
  "wrong candidate slot or missing live controls"

end CerberusLifetimeJoin

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: BmcLifetimeJoin.lean JOIN_TRACE")
  match CerberusLifetimeJoin.check (← IO.FS.readFile path) with
  | .ok () => IO.println "PASS reported Load/Kill source, pointer and Event associations"
  | .error reason => throw (IO.userError reason)
