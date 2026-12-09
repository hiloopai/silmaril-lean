module

import NinjaImport
import Silmaril.Machine.BNIL.Ninja.Witness
-- Load the executable definitions for lean --run.
meta import NinjaImport
meta import Silmaril.Machine.BNIL.Ninja.Witness

open BnilVarint Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Ninja

private def layout := fixtureLayout.toMemoryLayout

/-- Source fuel counts blocks. The executable interpreter charges each
    instruction, including the loads extracted from expressions. -/
private def trial (src : Lift) (p : Program) (calls : List Invocation)
    (resultAddr word : UInt64) : Except String Unit := do
  let some out := outcomes? src layout calls {} 128 | throw "no completed source execution"
  let source ← out
  let core ← runInvocations p layout calls {} 4096
  unless source.returns == core.returns && source.state.trace == core.state.trace &&
      source.state.memory == core.state.memory do throw "different return, event or byte map"
  unless (← loadBytes source.state.memory resultAddr 8 .little) == word do
    throw "incorrect decoded word"

private def fault (src : Lift) (p : Program) (call : Invocation) (reason : String) :
    Except String Unit := do
  let some (.error msg) := outcome? src layout call {} 128 | throw "expected a source fault"
  let .error err := run p layout call.tag call.target call.args {} 4096 | throw "expected a core fault"
  unless msg == err && msg.startsWith reason do throw s!"unexpected fault: {msg} / {err}"

private def exercise (src : Lift) (p : Program) : Except String Unit := do
  for (word, direct) in BnilVarint.cases do
    trial src p (invocations fixtureABI fixtureLayout word direct) fixtureLayout.result.base word
  let buf := fixtureLayout.buffer.base
  let sp := fixtureABI.frame
  -- A decode overwriting its input region exercises aliases with distinct tags.
  let word := 0x123456789abcdef0
  trial src p [⟨17, fixtureABI.put, [buf, word, sp]⟩,
    ⟨42, fixtureABI.get, [buf, buf, sp]⟩] buf word
  fault src p ⟨7, fixtureABI.get, [buf, buf, sp]⟩ "uninitialized byte"
  fault src p ⟨8, fixtureABI.get, [0, buf, sp]⟩ "out-of-bounds"
  fault src p ⟨9, fixtureABI.put, [0, 3, sp]⟩ "out-of-bounds"
  unless (outcome? src layout ⟨10, fixtureABI.length, [word, sp]⟩ {} 0).isNone do
    throw "zero block budget reported a completion"
  unless (outcome? src layout ⟨11, fixtureABI.length, [word]⟩ {} 128).isNone do
    throw "missing ABI argument reported a completion"

/-- Removing the first byte read in the decoder still leaves a structurally
    valid program. The translation certificate must notice the missing load. -/
private def dropLoad (src : Lift) (p : Program) : Except String Unit := do
  let fns := p.functions.modify fixtureABI.get fun fn =>
    {fn with blocks := fn.blocks.modify 0 fun b => {b with body := b.body.filter fun
      | .load .. => false
      | _ => true}}
  let changed : Program := ⟨fns⟩
  changed.validate
  if (certify src changed).isOk then throw "certified a program after deleting its entry load"

/-- Slot names are absent from the emitted AST. This mutation must fail the
    scratch check even though translation still produces exactly p. -/
private def exposeTemp (src : Lift) (p : Program) : Except String Unit := do
  let fns := src.functions.modify fixtureABI.get fun fn =>
    {fn with names := fn.names.map fun name => if name.startsWith "$load" then "user" else name}
  let edited : Lift := ⟨fns⟩
  unless edited.emit = p do throw "unexpected change to emitted instructions"
  if (certify edited p).isOk then throw "accepted a load into a source slot"

private def replaceLLIL (root code : Lean.Json) : Except String (Lift × Program) := do
  let fns ← field root "functions"
  let len ← field fns "sqlite3VarintLen"
  let edited := fns.setObjVal! "sqlite3VarintLen" (len.setObjVal! "instructions" code)
  checkedImport .llil (root.setObjVal! "functions" edited)

/-- Both candidate failures are observable. A lazy AND would skip its
    uninitialized read. Checking the destination before the store payload
    would instead report an out-of-bounds write. -/
private def loadOrder (root : Lean.Json) : Except String Unit := do
  let call : Invocation := ⟨23, fixtureABI.length, [0, fixtureABI.frame]⟩
  for code in [r#"[
    ["SET_REG",8,"rax",["AND",8,["CONST",8,0],["LOAD",8,["CONST",8,4096]]]],
    ["RET",0,["POP",8]]]"#, r#"[
    ["STORE",1,["CONST",8,0],["LOAD",1,["CONST",8,4096]]],
    ["SET_REG",4,"eax",["CONST",4,1]],["RET",0,["POP",8]]]"#] do
    let (src, p) ← replaceLLIL root (← Lean.Json.parse code)
    fault src p call "uninitialized byte at 4096"

/-- Force the high half of RAX to be observable after a write to EAX.
    AL must also select just the low byte of 257. -/
private def registerWrite (root : Lean.Json) : Except String Unit := do
  let code ← Lean.Json.parse r#"[
    ["SET_REG",8,"rax",["CONST",8,-1]],
    ["SET_REG",4,"eax",["CONST",4,257]],
    ["SET_REG",8,"rax",["ADD",8,["LSR",8,["REG",8,"rax"],["CONST",1,32]],
      ["ZX",8,["REG",1,"al"]]]],
    ["RET",0,["POP",8]]]"#
  let (src, p) ← replaceLLIL root code
  let call : Invocation := ⟨0, fixtureABI.length, [0, fixtureABI.frame]⟩
  let some (.ok (x, _)) := outcome? src layout call {} 1 | throw "register probe failed"
  let (y, _) ← run p layout call.tag call.target call.args
  unless x == 1 && y == 1 do throw "incorrect low-byte read or high-half extension"

/-- An undefined register is outside the execution relation, even when
    the instruction sequence passes structural validation. -/
private def unbound (root : Lean.Json) : Except String Unit := do
  let edited ← Lean.Json.parse (root.compress.replace
    r#"["SET_REG",4,"eax",["CONST",4,1]]"# r#"["SET_REG",4,"eax",["REG",4,"eax"]]"#)
  let (src, p) ← checkedImport .llil edited
  let args := [0, fixtureABI.frame]
  let .error msg := run p layout 0 fixtureABI.length args | throw "expected undefined EAX"
  unless msg.startsWith "read of undefined local" &&
      (outcome? src layout ⟨0, fixtureABI.length, args⟩ {} 128).isNone do
    throw "undefined local misclassified as a completed execution"

private def reject (tier : Tier) (root : Lean.Json) (before after reason : String) :
    Except String Unit := do
  let text := root.compress
  unless text.contains before do throw s!"mutation did not match: {before}"
  let edited ← Lean.Json.parse (text.replace before after)
  let .error msg := checkedImport tier edited | throw s!"accepted mutation: {after}"
  unless msg.contains reason do throw s!"expected {reason}, got {msg}"

/-- Exercise the ordinary importer directly. The certificate decoder separately
    restricts names to the numeric identifier#version grammar. -/
private def nameProbe (root : Lean.Json) (tier : Tier) (code : String) (expected : UInt64) :
    Except String Unit := do
  let entries ← field root "functions"
  let len ← field entries "sqlite3VarintLen"
  let edited := entries.setObjVal! "sqlite3VarintLen" (len.setObjVal! tier.name (← Lean.Json.parse code))
  let input := root.setObjVal! "functions" edited
  let p ← importTier tier input
  let initial : State := {memory := ({} : Memory).insert 4096 7}
  let (x, _) ← run p layout 0 fixtureABI.length [5, fixtureABI.frame] initial
  unless x == expected do throw s!"{tier.name} slot collision: expected {expected}, got {x}"
  if (checkedImport tier input).isOk then throw "certified noncanonical SSA names"

private def nameCollisions (root : Lean.Json) : Except String Unit := do
  for tier in [Tier.mlilSSA, .hlilSSA] do
    -- Slot 2 used to be interned as "$load2", replacing the argument 5
    -- with byte 7 before the addition. This returned 14 instead of 12.
    nameProbe root tier r#"{"params":["$load2"],"blocks":{
      "0":{"phis":{},"memory_phi":null,"body":[
        ["RET",0,[["ADD",8,["VAR_SSA",8,"$load2"],
          ["ZX",8,["LOAD_SSA",1,["CONST",8,4096],0]]]]]]}}}"# 12
    -- An SSA assignment named rsp must not redirect frame-relative addressing.
    nameProbe root tier r#"{"params":["x"],"blocks":{
      "0":{"phis":{},"memory_phi":null,"body":[
        ["SET_VAR_SSA",8,"rsp",["VAR_SSA",8,"x"]],
        ["RET",0,[["ADDRESS_OF",8,-1]]]]}}}"# (fixtureABI.frame - 1)
    -- A parameter named rsp must remain distinct even through phi selection.
    nameProbe root tier r#"{"params":["rsp"],"blocks":{
      "0":{"phis":{},"memory_phi":null,"body":[["GOTO",0,1]]},
      "1":{"phis":{"$load2":{"0":"rsp"}},"memory_phi":null,"body":[
        ["RET",0,[["VAR_SSA",8,"$load2"]]]]}}}"# 5

/-- Edge coverage alone cannot establish the original association of a phi
    list with predecessors. An unavailable value must fail, while a different
    available operand changes the source program and its imported result. -/
private def phiMapping (root : Lean.Json) : Except String Unit := do
  let text := root.compress
  let before := r#"{"11":"1729382257013030916#3","5":"1729382257013030916#1"}"#
  let swapped := r#"{"11":"1729382257013030916#1","5":"1729382257013030916#3"}"#
  let bad ← Lean.Json.parse (text.replace before swapped)
  let .error msg := importTier .mlilSSA bad | throw "accepted loop value on the first entry edge"
  unless msg.contains "unavailable on edge 5 -> 6" do throw msg
  reject .mlilSSA root before swapped "unavailable on edge 5 -> 6"
  -- Use the unshifted parameter on edge 5 instead of the initial shift.
  let changed ← Lean.Json.parse (text.replace
    r#"{"11":"1729382257020370960#3","5":"1729382257020370960#1"}"#
    r#"{"11":"1729382257020370960#3","5":"1729382257020370944#0"}"#)
  let call : Invocation := ⟨0, fixtureABI.length, [128, fixtureABI.frame]⟩
  for (input, expected) in [(root, 2), (changed, 3)] do
    let (src, p) ← checkedImport .mlilSSA input
    let some (.ok (x, _)) := outcome? src layout call {} 32 | throw "incomplete phi regression"
    let (y, _) ← run p layout call.tag call.target call.args
    unless x == expected && y == expected do throw s!"wrong phi result {x}, {y}, expected {expected}"

private def mutations (root : Lean.Json) : Except String Unit := do
  reject .llil root r#""eax":["rax",0,4]"# r#""eax":["rax",1,4]"# "invalid x86-64 slice"
  reject .llil root r#"["POP",8]"# r#"["POP",8,0]"# "POP"
  for tier in [Tier.mlilSSA, .hlilSSA] do
    reject tier root r#"["LOAD_SSA",1,["VAR_SSA",8,"1729382257020370944#0"],0]"#
      r#"["LOAD_SSA",1,["VAR_SSA",8,"1729382257020370944#0"],99]"# "read uses memory version"
    reject tier root r#"["VAR_SSA",4,"1729382257013030916#3"]"#
      r#"["VAR_SSA",8,"1729382257013030916#3"]"# "SSA read width mismatch"
    reject tier root r#""params":["1729382257020370944#0"]"# r#""params":["$load1"]"#
      "incoming SSA parameter"
  reject .llil root r#"["LSR",8,["REG",8,"rdi"],["CONST",1,7]]"#
    r#"["LSR",8,["REG",8,"rdi"],["CONST",1,64]]"# "shift count out of range"
  reject .mlilSSA root r#""memory_phi":[2,{"3":1,"35":3}]"#
    r#""memory_phi":[2,{"3":3,"35":1}]"# "wrong incoming memory version"

public def main : IO Unit := do
  let root ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile "../fixtures/varint.json"))
  for tier in tiers do
    let (src, p) ← IO.ofExcept (checkedImport tier root)
    IO.ofExcept (exercise src p)
    IO.ofExcept (dropLoad src p)
    IO.ofExcept (exposeTemp src p)
    IO.println (s!"{tier.name} passed {src.functions.size} functions, {BnilVarint.cases.length} trials, " ++
      "alias, faults and certificate mutations")
  IO.ofExcept (loadOrder root)
  IO.println "Strict AND and store payload fault ordering passed."
  IO.ofExcept (registerWrite root)
  IO.ofExcept (unbound root)
  IO.ofExcept (nameCollisions root)
  IO.println "Ordinary SSA imports passed the $load2 and rsp collision regressions."
  IO.ofExcept (phiMapping root)
  IO.println "Unavailable phi rejected. MLIL length(128) changed from 2 to 3 on both sides."
  IO.ofExcept (mutations root)
  IO.println "Register probe passed. Undefined input excluded. Malformed exports rejected."
