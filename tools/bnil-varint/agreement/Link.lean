module

public import Silmaril.Machine.BNIL.Defs
import Import
import Silmaril.Machine.BNIL.Agreement.GetFixtures
import Silmaril.Machine.BNIL.Agreement.Defs
meta import Import
meta import Silmaril.Machine.BNIL.Agreement.GetFixtures
meta import Silmaril.Machine.BNIL.Agreement.Defs

open Lean (Json toJson)
open BnilVarint Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Agreement

-- Compare the complete syntax trees, including slot and edge order, without a
-- printer, hash or normalization step. These instances are local to the tool.
deriving instance DecidableEq for Endian, Unary, Binary, Cast, Expr, Stmt, Phi, Term, Block, Function

structure Lifts where
  ll : Program
  ml : Program
  hl : Program

def readLifts (root : Json) : Except String Lifts := do
  return ⟨← importLLIL root, ← importMLILSSA root, ← importHLILSSA root⟩

def Lifts.linked (ps : Lifts) : Bool :=
  decide (Linked ps.ll ps.ml ps.hl ∧ Decoder ps.ll getLL ∧ Decoder ps.ml getML ∧ Decoder ps.hl getHL)

def Lifts.get (ps : Lifts) : Tier → Program
  | .llil => ps.ll
  | .mlilSSA => ps.ml
  | .hlilSSA => ps.hl

/-- Each path descends through existing JSON object keys or array indices. -/
def replaceAt (replacement : Json) : List String → Json → Except String Json
  | [], _ => pure replacement
  | key :: rest, .arr a => do
    let some i := key.toNat? | throw s!"expected an array index, got {key}"
    if h : i < a.size then
      return .arr (a.set i (← replaceAt replacement rest a[i]))
    throw s!"bad array index {i}"
  | key :: rest, j => do
    let child ← j.getObjVal? key
    return j.setObjVal! key (← replaceAt replacement rest child)

-- Swap both address/payload pairs but keep the memory version chain in place.
-- The two disjoint stores give identical final bytes in either order.
def reverseStores (root : Json) (path : List String) : Except String Json := do
  let body ← ("functions" :: path).foldlM field root
  let first ← atJ body 0
  let second ← atJ body 1
  let mut result := body
  for i in [2, 5] do
    result ← replaceAt (← atJ second i) ["0", toString i] result
    result ← replaceAt (← atJ first i) ["1", toString i] result
  return result

-- Both original and mutant must import, validate and return. Require an
-- observable difference as well as rejection by the theorem's syntax check.
def reject (root : Json) (ps : Lifts) (tier : Tier) (name : String) (call : Invocation)
    (path : List String) (replacement : Json) (initial : State := {}) : IO Unit := do
  let mutant ← IO.ofExcept (replaceAt replacement ("functions" :: path) root)
  let changed ← IO.ofExcept (readLifts mutant)
  if changed.linked then throw (IO.userError s!"{tier.name} accepted mutation to {name}")
  let observe (lifts : Lifts) := do
    let (ret, state) ← run (lifts.get tier) fixtureLayout.toMemoryLayout call.tag
      call.target call.args initial 50
    pure (ret, state.trace)
  let before ← IO.ofExcept (observe ps)
  let after ← IO.ofExcept (observe changed)
  if before == after then throw (IO.userError s!"no witness for mutation to {name}")
  IO.println s!"{tier.name} rejected {name} mutation on {call.args}: {repr before} vs {repr after}"

-- At 128 the very first loop iteration must select the initialized count.
-- The availability check catches this at import. On the earlier importer
-- require both certificate rejection and the precise missing-local fault.
def rejectSwappedPhi (root : Json) (ps : Lifts) : IO Unit := do
  let path := ["functions", "sqlite3VarintLen", "mlil_ssa", "blocks", "6", "phis",
    "1729382257013030916#2"]
  let phi ← IO.ofExcept (path.foldlM field root)
  let swapped := (phi.setObjVal! "5" (← IO.ofExcept (field phi "11"))).setObjVal! "11"
    (← IO.ofExcept (field phi "5"))
  let mutant ← IO.ofExcept (replaceAt swapped path root)
  let invoke := fun p => run p fixtureLayout.toMemoryLayout 2 3 [128, fixtureABI.frame] {} 50
  let (2, _) ← IO.ofExcept (invoke ps.ml) | throw (IO.userError "expected length 2")
  match importTier .mlilSSA mutant with
  | .error msg =>
    let expected := "mlil_ssa/sqlite3VarintLen: phi input 1729382257013030916#3 unavailable on edge 5 -> 6"
    unless msg == expected do throw (IO.userError msg)
    IO.println s!"mlil_ssa length(128) = 2, swapped count phi rejected at import: {msg}"
  | .ok ml =>
    if {ps with ml := ml : Lifts}.linked then throw (IO.userError "certified swapped MLIL count phi")
    let .error msg := invoke ml | throw (IO.userError "swapped phi unexpectedly returned")
    unless msg == "read of undefined local 5" do throw (IO.userError msg)
    IO.println s!"mlil_ssa length(128) = 2, swapped count phi rejected by certificate and faulted: {msg}"

-- Also exercise the unproved helper and longer decoder paths.
def replay (ps : Lifts) : IO Unit := do
  for (word, direct) in cases do
    let one := fun p => runVarint p fixtureLayout fixtureABI word direct
    let ll ← IO.ofExcept (one ps.ll)
    let ml ← IO.ofExcept (one ps.ml)
    let hl ← IO.ofExcept (one ps.hl)
    unless ll == ml && ml == hl && ll.decoded == word do
      throw (IO.userError s!"codec replay mismatch for {word}, direct={direct}")
  IO.println s!"{cases.length} full-codec cases matched across the three imports"

public def main : IO Unit := do
  let root ← IO.ofExcept (Json.parse (← IO.FS.readFile "../fixtures/varint.json"))
  let ps ← IO.ofExcept (readLifts root)
  unless ps.linked do throw (IO.userError "imports do not satisfy Agreement.Linked")
  IO.println "Linked holds for LLIL, MLIL SSA and HLIL SSA at slots 3 and 0, decoder footprints at slot 2"
  let len := fun x => Invocation.mk 2 3 [x, fixtureABI.frame]
  let put := fun x => Invocation.mk 0 0 [fixtureLayout.buffer.base, x, fixtureABI.frame]
  rejectSwappedPhi root ps
  reject root ps .llil "length shift" (len 64)
    ["sqlite3VarintLen", "instructions", "0", "3", "3", "2"] (toJson 6)
  reject root ps .mlilSSA "loop phi back edge" (len 16384)
    ["sqlite3VarintLen", "mlil_ssa", "blocks", "6", "phis", "1729382257013030916#2", "11"]
    (.str "1729382257013030916#1")
  reject root ps .hlilSSA "put guard" (put 127)
    ["sqlite3PutVarint", "hlil_ssa", "blocks", "0", "body", "0", "2", "3", "2"] (toJson 126)
  reject root ps .hlilSSA "put store offset" (put 128)
    ["sqlite3PutVarint", "hlil_ssa", "blocks", "5", "body", "0", "2", "3", "2"] (toJson 0)
  let body := ["sqlite3PutVarint", "hlil_ssa", "blocks", "5", "body"]
  reject root ps .hlilSSA "put store order" (put 128) body (← IO.ofExcept (reverseStores root body))
  let get := Invocation.mk 1 2 [fixtureLayout.buffer.base, fixtureLayout.result.base, fixtureABI.frame]
  let one : State := {memory := storeBytes {} fixtureLayout.buffer.base 1 .little 42}
  let two : State := {memory := storeBytes {} fixtureLayout.buffer.base 2 .little 0x0081}
  reject root ps .hlilSSA "get payload phi" get
    ["sqlite3GetVarint", "hlil_ssa", "blocks", "43", "phis", "1729382257013031170#9", "3"]
    (.str "1729382257020370944#0") one
  reject root ps .mlilSSA "get payload shift" get
    ["sqlite3GetVarint", "mlil_ssa", "blocks", "16", "body", "0", "3", "3", "2"]
    (toJson 6) two
  replay ps
