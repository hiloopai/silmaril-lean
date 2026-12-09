module

public import Silmaril.Machine.BNIL.Defs
import Import
import Silmaril.Machine.BNIL.Agreement.Fixtures
meta import Import
meta import Silmaril.Machine.BNIL.Agreement.Fixtures

open Lean (Json toJson)
open BnilVarint Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Agreement

-- Compare the complete syntax trees, including slot and edge order, without a
-- printer, hash or normalization step. These instances are local to the tool.
deriving instance DecidableEq for Endian, Unary, Binary, Cast, Expr, Stmt, Phi, Term, Block, Function

def expected (tier : Tier) : Function × Function :=
  match tier with
  | .llil => (lengthLL, putLL)
  | .mlilSSA => (lengthML, putML)
  | .hlilSSA => (lengthHL, putHL)

def linked (tier : Tier) (p : Program) : Bool :=
  let (len, put) := expected tier
  decide (p.functions[3]? = some len ∧ p.functions[0]? = some put)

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

-- An import error is a test failure. Each edit must still lower and validate,
-- and the same structural check used for the original must reject the result.
def reject (root : Json) (tier : Tier) (name : String) (path : List String)
    (replacement : Json) : IO Unit := do
  let mutant ← IO.ofExcept (replaceAt replacement ("functions" :: path) root)
  let program ← IO.ofExcept (importTier tier mutant)
  if linked tier program then
    throw (IO.userError s!"{tier.name} accepted mutation to {name}")
  IO.println s!"{tier.name} rejected mutation to {name}"

public def main : IO Unit := do
  let root ← IO.ofExcept (Json.parse (← IO.FS.readFile "../fixtures/varint.json"))
  for tier in tiers do
    let program ← IO.ofExcept (importTier tier root)
    unless linked tier program do
      throw (IO.userError s!"{tier.name} differs from the certified functions")
    IO.println s!"{tier.name} matched sqlite3VarintLen and sqlite3PutVarint"
  reject root .llil "length shift"
    ["sqlite3VarintLen", "instructions", "0", "3", "3", "2"] (toJson 6)
  reject root .mlilSSA "loop phi back edge"
    ["sqlite3VarintLen", "mlil_ssa", "blocks", "6", "phis", "1729382257013030916#2", "11"]
    (.str "1729382257013030916#1")
  reject root .hlilSSA "put guard"
    ["sqlite3PutVarint", "hlil_ssa", "blocks", "0", "body", "0", "2", "3", "2"] (toJson 126)
  reject root .hlilSSA "put store offset"
    ["sqlite3PutVarint", "hlil_ssa", "blocks", "5", "body", "0", "2", "3", "2"] (toJson 0)
