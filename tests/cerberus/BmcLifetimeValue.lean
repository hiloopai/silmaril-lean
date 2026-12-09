module

/-! Check the projected value-side wire for the standalone lifetime probe.
AST IDs are equality classes reported by the native checker, not authenticated
Z3 handles. Join those classes before comparing any measured integers. -/

namespace CerberusLifetimeValue

private def require (ok : Bool) (why : String) : Except String Unit :=
  unless ok do throw why

private def natural (s : String) : Except String Nat := do
  let some n := s.toNat? | throw "invalid natural"
  require (s == toString n) "noncanonical natural"
  return n

private def integer (s : String) : Except String Int := do
  let some n := s.toInt? | throw "invalid integer"
  require (s == toString n) "noncanonical integer"
  return n

private def sample (line tag : String) (ids : List Nat) : Except String Int := do
  let ["LIFETIME_VALUE", "sample", model, c, l, r, ret, cv, rv, v,
      "queue-3", "same-value-true-rejected"] := line.splitOn " " | throw "invalid model sample"
  require (model == tag) "wrong SAT acquisition"
  require ((← [c,l,r,ret].mapM natural) == ids) "cross-model or wrong sample handle"
  let [cv, rv, v] ← [cv,rv,v].mapM integer | throw "invalid model values"
  require (cv == rv && rv == v) "projected values disagree within the sample"
  return v

private def parent := include_str "fixtures/lifetime-load-kill-join-v1.trace"

/-- The checkpoint and enumerator readouts stay separate. The independent Raw
measurement is compared with the enumerated return, after the identity join. -/
private def check (wire join raw : String) : Except String (Int × Int × Int) := do
  require (join == parent) "not the pinned Load/Kill identity receipt"
  let [_, load, _, _] := join.trimAscii.toString.splitOn "\n" | throw "invalid parent join"
  let some event := (load.splitOn " ")[11]? | throw "missing parent Load Event"
  let [pin, common, receiver, returning, control, checkpoint, enumerator] :=
    wire.trimAscii.toString.splitOn "\n" | throw "wrong value wire length"
  require (pin == "LIFETIME_VALUE v1 b3e11ea334e95359907d4abf9194f0e7fedc6c6a") "wrong value wire pin"
  let ["LIFETIME_VALUE", "common", "219", "5", e, "248", cmRoot, cm, scalar] :=
    common.splitOn " " | throw "wrong Common Load row"
  let ["LIFETIME_VALUE", "receiver", "7", rcRoot, rcRhs, receiver] :=
    receiver.splitOn " " | throw "wrong receiver row"
  let ["LIFETIME_VALUE", "return", "222", "223", "1", retRoot, scrutinee, ret] :=
    returning.splitOn " " | throw "wrong return row"
  let ["LIFETIME_VALUE", "control", original, foreign, wrongRoot] :=
    control.splitOn " " | throw "missing wrong-alias control"
  let distinct ← [e, cmRoot, cm, scalar, rcRoot, receiver, retRoot, ret, wrongRoot].mapM natural
  require (distinct.eraseDups.length == distinct.length) "collapsed AST classes"
  require (e == event && rcRhs == scalar && scrutinee == receiver) "disconnected value chain"
  require (original == receiver && foreign == scalar) "wrong control endpoints"
  let ids ← [cm, scalar, receiver, ret].mapM natural
  let before ← sample checkpoint "checkpoint-before-enumeration" ids
  let first ← sample enumerator "enumerator-sat-0-before-block" ids
  let [measured] := (raw.splitOn "\n").filter (·.startsWith "RAW_LIFETIME_RETURN ") |
    throw "missing or repeated Raw observation"
  let ["RAW_LIFETIME_RETURN", "specified_Int", n] := measured.splitOn " " | throw "Raw result is not specified"
  let n ← integer n
  require (first == n) "enumerated witness differs from Raw result"
  return (before, first, n)

private def fixture := include_str "fixtures/lifetime-load-kill-value-v1.trace"
private def join := parent
private def raw := "RAW_LIFETIME_RETURN specified_Int 17\n"

#guard (check fixture join raw).toOption == some (17, 17, 17)
#guard (check (fixture.replace "common 219 5 531" "common 219 5 534") join raw).isOk == false
#guard (check (fixture.replace "receiver 7 562 414 190" "receiver 7 562 690 190") join raw).isOk == false
#guard (check (fixture.replace "return 222 223 1 711 190" "return 222 223 1 711 414") join raw).isOk == false
#guard (check (fixture.replace "enumerator-sat-0-before-block" "checkpoint-before-enumeration") join raw).isOk == false
#guard (check (fixture.replace "enumerator-sat-0-before-block 484 414 190 690"
  "enumerator-sat-0-before-block 484 414 190 190") join raw).isOk == false
#guard (check (fixture.replace " queue-3" "") join raw).isOk == false
#guard (check (fixture.replace "control 190 414" "control 190 190") join raw).isOk == false
#guard (check fixture join (raw.replace "17" "18")).isOk == false
#guard (check (fixture.replace "checkpoint-before-enumeration 484 414 190 690 17 17 17"
  "checkpoint-before-enumeration 484 414 190 690 19 19 19") join raw).toOption == some (19, 17, 17)

end CerberusLifetimeValue

public def main (args : List String) : IO Unit := do
  let [wire, join, raw] := args | throw (IO.userError "usage: BmcLifetimeValue.lean VALUE_TRACE JOIN_TRACE RAW_STDOUT")
  match CerberusLifetimeValue.check (← IO.FS.readFile wire) (← IO.FS.readFile join) (← IO.FS.readFile raw) with
  | .error why => throw (IO.userError why)
  | .ok (checkpoint, first, measured) =>
      IO.println s!"PASS value chain: checkpoint {checkpoint}; first enumerated witness {first}; Raw {measured}"
