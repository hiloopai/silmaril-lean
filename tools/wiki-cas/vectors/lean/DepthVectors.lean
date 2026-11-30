module

import all Silmaril.Prototypes.Covalence.Hydrogen.ObjectCodecTest
import Silmaril.Wasm.Accel.FastHash
import Silmaril.Formats.Atproto.CidText
import Lean.Data.Json
meta import all Silmaril.Prototypes.Covalence.Hydrogen.ObjectCodecTest
meta import Silmaril.Wasm.Accel.FastHash
meta import Silmaril.Formats.Atproto.CidText
meta import Lean.Data.Json
-- As in the pinned tests: evaluation needs the bodies behind `O256.bytes`.
import all Mathlib.Data.Nat.Digits.Lemmas

/-!
# Depth-bound vectors of P10's bounded DASL profile

P10 reads and writes DRISL blocks with at most 126 nested lists and maps (a scalar has depth 0,
`[]` has depth 1), the bound of covalence-lib-dasl's `MAX_DEPTH`. Silmaril's Hydrogen codecs have
no such bound and are not changed; this emitter states the bound on the Lean side.

It writes, with Silmaril's own block encoder (`Block.encode` of `Wire.normal?`) and Silmaril's
BLAKE3/DRISL CID (`Cid.toText`):

- boundary vectors: `[[…[0]…]]` and `{"": {"": … {} …}}` nested 126 and 127 containers deep,
  each also decoded back by Silmaril's `Block.decode?`;
- the container depth of the pinned `ObjectCodecTest.deep` record (`hydrogen.json`), which lies
  outside the profile.

`expect` is `ok` when the depth is at most 126 and `TooDeep` otherwise. Run in the probe project
(see `generate.py`): `WIKI_DEPTH_OUT=out.json lake env lean DepthVectors.lean`.
-/

namespace Silmaril.Prototypes.Covalence.Hydrogen.WikiDepth

open Formats Formats.Bdasl Logic.HOLLight Object

/-- The deepest nesting of lists and maps P10's interoperable writers and readers accept. -/
def profileMaxDepth : Nat := 126

/-- Lists and maps nested around the deepest scalar; tags are transparent. -/
partial def depth : Cbor → Nat
  | .array items => 1 + (items.toArrayList.map depth).foldl max 0
  | .map entries => 1 + (entries.toMapList.map (depth ·.2)).foldl max 0
  | .tag _ content => depth content
  | .primitive _ => 0

def lists : Nat → Cbor
  | 0 => .primitive (.integer (.unsigned 0))
  | n + 1 => Wire.array [lists n]

/-- `n` maps; the innermost is empty. -/
def maps : Nat → Cbor
  | 0 => .primitive (.integer (.unsigned 0))
  | 1 => Cbor.textMapOfList []
  | n + 1 => Cbor.textMapOfList [("", maps n)]

def cidOf (bytes : Bytes) : Except String Cid := do
  let some digest := O256.ofList? (Silmaril.Wasm.Accel.Fast.blake3 bytes.data).toList
    | throw "BLAKE3 digest is not 32 bytes"
  return ⟨.drisl, .blake3, digest⟩

def expect (depth : Nat) : String := if depth ≤ profileMaxDepth then "ok" else "TooDeep"

def block (name : String) (tree : Cbor) : Except String (Bytes × Cid) := do
  let some value := Wire.normal? tree | throw s!"{name}: the tree is not a normal block"
  let bytes := Block.encode value
  unless (Block.decode? bytes).map (·.val) == some tree do
    throw s!"{name}: Block.decode? does not read the tree back"
  return (bytes, ← cidOf bytes)

def boundary (shape : String) (build : Nat → Cbor) (n : Nat) : Except String Lean.Json := do
  let tree := build n
  let name := s!"{shape}-{n}"
  unless depth tree == n do throw s!"{name}: depth {depth tree}"
  let (bytes, cid) ← block name tree
  return Lean.Json.mkObj [
    ("name", name), ("shape", shape), ("depth", n),
    ("bytes", Silmaril.Wasm.Accel.Fast.toHex bytes.data), ("cid", cid.toText),
    ("silmarilReads", true), ("expect", expect n)]

/-- The pinned 603-deep record, by name and CID; its bytes are in `hydrogen.json`. -/
def deepRecord : Except String Lean.Json := do
  let deep : Judgment Cid := ⟨ObjectCodecTest.deep 12, ObjectCodecTest.deep 200⟩
  let name := "ObjectCodecTest.deep"
  let some tree := Object.Codec.judgment.tree? deep | throw s!"{name}: no tree"
  let (bytes, cid) ← block name tree
  return Lean.Json.mkObj [
    ("name", name), ("in", "hydrogen.json"), ("depth", depth tree), ("size", bytes.data.size),
    ("cid", cid.toText), ("silmarilReads", (Object.Codec.judgment.read? tree).isSome),
    ("expect", expect (depth tree))]

#eval show IO Unit from do
  let some out ← IO.getEnv "WIKI_DEPTH_OUT" | throw (IO.userError "set WIKI_DEPTH_OUT")
  let vectors := [("lists", lists), ("maps", maps)].flatMap fun (shape, build) =>
    [profileMaxDepth, profileMaxDepth + 1].map (boundary shape build)
  match vectors.mapM id, deepRecord with
  | .ok vectors, .ok deep =>
      let doc := Lean.Json.mkObj [("maxDepth", profileMaxDepth),
        ("boundary", Lean.Json.arr vectors.toArray), ("outOfProfile", Lean.Json.arr #[deep])]
      IO.FS.writeFile out (doc.pretty ++ "\n")
      IO.println s!"wrote {vectors.length} boundary vectors and 1 out-of-profile record to {out}"
  | .error message, _ | _, .error message => throw (IO.userError message)

end Silmaril.Prototypes.Covalence.Hydrogen.WikiDepth
