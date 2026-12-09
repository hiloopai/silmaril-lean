module

import integration.Certificate
import Silmaril.Machine.BNIL.Ninja.Witness
import Silmaril.Machine.BNIL.Agreement.Defs
meta import integration.Certificate
meta import Silmaril.Machine.BNIL.Ninja.Witness
meta import Silmaril.Machine.BNIL.Agreement.Defs

open BnilVarint BnilVarint.Integration Silmaril.Machine.BNIL Ninja

private def layout := fixtureLayout.toMemoryLayout

private def same (a b : Except String RunResult) : Bool :=
  match a, b with
  | .error x, .error y => x == y
  | .ok x, .ok y => x.returns == y.returns && x.state.trace == y.state.trace &&
      x.state.memory == y.state.memory
  | _, _ => false

private def replay {root : Lean.Json} (cert : Certificate root) (cs : List Invocation)
    (initial : State := {}) : Except String (Except String RunResult) := do
  let expected := runInvocations cert.llProgram layout cs initial 4096
  for (src, p) in [(cert.ll, cert.llProgram), (cert.ml, cert.mlProgram),
      (cert.hl, cert.hlProgram)] do
    let some source := outcomes? src layout cs initial 128 | throw "no finite witness"
    unless same source expected && same (runInvocations p layout cs initial 4096) expected do
      throw "different return, bytes, event sequence or fault"
  return expected

private def trials {root : Lean.Json} (cert : Certificate root) : Except String Unit := do
  unless layout.valid do throw "invalid layout"
  unless Agreement.Linked cert.llProgram cert.mlProgram cert.hlProgram do throw "program link failed"
  for (word, direct) in BnilVarint.cases do
    let out ← (← replay cert (invocations fixtureABI fixtureLayout word direct))
    unless (← loadBytes out.state.memory fixtureLayout.result.base 8 .little) == word &&
        out.returns[2]? == some (Agreement.measured word) do throw s!"codec mismatch on {word}"
  let buf := fixtureLayout.buffer.base
  let initial := Agreement.writeByte 7 buf 42 {}
  let put := fun addr x => Invocation.mk 9 0 [addr, x, fixtureABI.frame]
  let len := Invocation.mk 10 3 [0x8000000000000000, fixtureABI.frame]
  let out ← (← replay cert [put buf 128, len, put buf 127] initial)
  unless out.returns == #[2, 10, 1] && out.state.trace.map (·.addr) == #[buf, buf+1, buf, buf] do
    throw "mixed call replay missed a return or an ordered store"
  for addr in [0, buf-1] do
    let .error msg ← replay cert [len, put addr 128, len] initial | throw "expected a fault"
    unless msg.startsWith "out-of-bounds" do throw msg

/-- The edited programs still pass the full translation check. The structural
certificate must reject them and each edit must change a decoded return. -/
private def reject (root : Lean.Json) (tier : Tier) (before after reason : String)
    (call : Invocation) (old new : UInt64) : Except String Unit := do
  let changed ← Lean.Json.parse (root.compress.replace before after)
  let .error msg := check changed | throw "certified modified code"
  unless msg == reason do throw s!"unexpected rejection: {msg}"
  for (input, expected) in [(root, old), (changed, new)] do
    let (src, p) ← checkedImport tier input
    let some (.ok (x, _)) := outcome? src layout call {} 30 | throw "missing decoded result"
    let (y, _) ← run p layout call.tag call.target call.args {} 50
    unless x == expected && y == expected do throw s!"expected {expected}, got {x}, {y}"

public def main : IO Unit := do
  let root ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../fixtures/varint.json"))
  let cert ← IO.ofExcept (check root)
  IO.println "LLIL, MLIL SSA, HLIL SSA checkedImport passed. Six complete decoded slots matched."
  IO.ofExcept (trials cert)
  IO.println s!"Agreement.Linked passed. All six executions matched on {BnilVarint.cases.length} codec trials."
  IO.println "Mixed calls returned [2, 10, 1] with ordered stores. Both store faults matched."
  IO.ofExcept (reject root .mlilSSA
    r#"{"11":"1729382257020370960#3","5":"1729382257020370960#1"}"#
    r#"{"11":"1729382257020370960#3","5":"1729382257020370944#0"}"#
    "length certificate mismatch" ⟨5, 3, [128, fixtureABI.frame]⟩ 2 3)
  IO.ofExcept (reject root .hlilSSA
    r#"["CMP_ULE",8,["VAR_SSA",8,"1729382257019322368#0"],["CONST",8,127]]"#
    r#"["CMP_ULE",8,["VAR_SSA",8,"1729382257019322368#0"],["CONST",8,126]]"#
    "short put certificate mismatch" ⟨9, 0, [fixtureLayout.buffer.base, 127, fixtureABI.frame]⟩ 1 2)
  IO.println "Rejected checked mutants. MLIL length(128) changed 2 → 3 and HLIL put(127) changed 1 → 2."
