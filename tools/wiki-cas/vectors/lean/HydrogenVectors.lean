module

import all Silmaril.Prototypes.Covalence.Hydrogen.ObjectCodecTest
import all Silmaril.Prototypes.Covalence.Hydrogen.LexiconsTest
import all Silmaril.Prototypes.Covalence.Hydrogen.JsonTest
import all Silmaril.Prototypes.Covalence.Hydrogen.Ground.CodecTest
import Silmaril.Wasm.Accel.FastHash
import Silmaril.Formats.Atproto.CidText
import Lean.Data.Json
meta import all Silmaril.Prototypes.Covalence.Hydrogen.ObjectCodecTest
meta import all Silmaril.Prototypes.Covalence.Hydrogen.LexiconsTest
meta import all Silmaril.Prototypes.Covalence.Hydrogen.JsonTest
meta import all Silmaril.Prototypes.Covalence.Hydrogen.Ground.CodecTest
meta import Silmaril.Wasm.Accel.FastHash
meta import Silmaril.Formats.Atproto.CidText
meta import Lean.Data.Json
-- As in the pinned tests: evaluation needs the bodies behind `O256.bytes`.
import all Mathlib.Data.Nat.Digits.Lemmas

/-!
# Hydrogen Lexicon record vectors

Emits the canonical DRISL bytes that Silmaril's own encoders produce for the sample values of the
pinned Hydrogen tests (`ObjectCodecTest`, `LexiconsTest`, `JsonTest`, `Ground/CodecTest`), with
their BLAKE3/DRISL CIDs as Silmaril prints them (`Cid.toText`), Silmaril's Lexicon verdict
(`Formats.Lexicon.validate` on the generated catalogue) and its schema reader's verdict. Samples
are the tests' own definitions, imported with `import all`; values the tests build inline are
copied verbatim and say so in `expr`.

Run in the probe project (see `generate.py`): `WIKI_VECTORS_OUT=out.json lake env lean
HydrogenVectors.lean`. Not a Silmaril module and not checked by Silmaril.
-/

namespace Silmaril.Prototypes.Covalence.Hydrogen.WikiVectors

open Formats Formats.Bdasl Formats.Lexicon Logic.HOLLight Object

/-- One sample: the Lexicon definition it is checked against, the pinned source, the tree, the
bytes of the checked encoder when the test uses one, and the matching Silmaril reader. -/
structure Sample where
  name : String
  ref : String
  file : String
  expr : String
  tree : Option Cbor
  encoded : Option (Option Bytes) := none
  reads : Cbor → Bool

def hydrogen : String := "Silmaril/Prototypes/Covalence/Hydrogen/"

def termReads (value : Cbor) : Bool := (Checker.Schema.term.read? value).isSome
def judgmentReads (value : Cbor) : Bool := (Object.Codec.judgment.read? value).isSome
def proofReads (value : Cbor) : Bool := (Object.Codec.proof.read? value).isSome

/-- `ObjectCodecTest`: CIDs inside the samples are `⟨.drisl, .blake3, 7⟩`. -/
def objectCodecTest : List Sample :=
  let file := hydrogen ++ "ObjectCodecTest.lean"
  let proof (name : String) (certificate : Object.Certificate Cid) : Sample :=
    { name := "ObjectCodecTest." ++ name, ref := Object.Codec.proofNsid, file,
      expr := "Codec.proof.encodeBytes? " ++ name, tree := Object.Codec.proof.tree? certificate,
      encoded := some (Object.Codec.proof.encodeBytes? certificate), reads := proofReads }
  let deep : Judgment Cid := ⟨ObjectCodecTest.deep 12, ObjectCodecTest.deep 200⟩
  let withStratum : Option Cbor := do
    let tree ← Object.Codec.proof.tree? ObjectCodecTest.select
    return Wire.object Object.Codec.proofNsid [("stratum", .primitive (.integer (.unsigned 0))),
      ("proof", (Wire.textMap? tree |>.bind (·.get? "proof")).getD Wire.null)]
  [ { name := "ObjectCodecTest.judgment", ref := Object.Codec.judgmentNsid, file,
      expr := "Codec.judgment.encodeBytes? judgment",
      tree := Object.Codec.judgment.tree? ObjectCodecTest.judgment,
      encoded := some (Object.Codec.judgment.encodeBytes? ObjectCodecTest.judgment),
      reads := judgmentReads },
    proof "select" ObjectCodecTest.select,
    proof "kernelFact" ObjectCodecTest.kernelFact,
    proof "pathFact" ObjectCodecTest.pathFact,
    proof "unfoldFact" ObjectCodecTest.unfoldFact,
    { name := "ObjectCodecTest.deep", ref := Object.Codec.judgmentNsid, file,
      expr := "Codec.judgment.encodeBytes? ⟨deep 12, deep 200⟩", tree := Object.Codec.judgment.tree? deep,
      encoded := some (Object.Codec.judgment.encodeBytes? deep), reads := judgmentReads },
    { name := "ObjectCodecTest.withStratum", ref := Object.Codec.proofNsid, file,
      expr := "inline in the stratum #guard: proof of `select` plus (\"stratum\", 0)",
      tree := withStratum, reads := proofReads } ]

/-- `LexiconsTest`: CIDs inside the samples are `⟨.drisl, .sha256, 7⟩`. -/
def lexiconsTest : List Sample :=
  let file := hydrogen ++ "LexiconsTest.lean"
  let proof (name : String) (certificate : Object.Certificate Cid) : Sample :=
    { name := "LexiconsTest." ++ name, ref := Object.Codec.proofNsid, file,
      expr := "Object.Codec.proof.tree? " ++ name, tree := Object.Codec.proof.tree? certificate,
      encoded := some (Object.Codec.proof.encodeBytes? certificate), reads := proofReads }
  let groundJudgment : Assertions.Judgment Atoms.Atom Cid :=
    ⟨Assertions.Expr.top, .atom LexiconsTest.atom⟩
  let judgment (name expr : String) (tree : Cbor) : Sample :=
    { name := "LexiconsTest." ++ name, ref := Object.Codec.judgmentNsid, file, expr,
      tree := some tree, reads := judgmentReads }
  let context := LexiconsTest.context
  let conclusion := LexiconsTest.conclusion
  [ { name := "LexiconsTest.term", ref := Checker.Schema.termNsid, file,
      expr := "Checker.Schema.term.tree? term", tree := Checker.Schema.term.tree? LexiconsTest.term,
      encoded := some (Checker.Schema.term.encodeBytes? LexiconsTest.term), reads := termReads },
    { name := "LexiconsTest.judgment", ref := Object.Codec.judgmentNsid, file,
      expr := "Object.Codec.judgment.tree? judgment",
      tree := Object.Codec.judgment.tree? LexiconsTest.judgment,
      encoded := some (Object.Codec.judgment.encodeBytes? LexiconsTest.judgment),
      reads := judgmentReads },
    proof "select" LexiconsTest.select,
    proof "kernelFact" LexiconsTest.kernelFact,
    proof "pathFact" LexiconsTest.pathFact,
    { name := "LexiconsTest.kernelProofRefl", ref := "inc.compsci.covalence.kernelProof#refl", file,
      expr := "Checker.Schema.kernelProofTree? (.refl x)",
      tree := Checker.Schema.kernelProofTree? (.refl LexiconsTest.x),
      reads := fun value => (Checker.Schema.kernelProof? value).isSome },
    { name := "LexiconsTest.groundCertificate", ref := "inc.compsci.covalence.meta.proof", file,
      expr := "Ground.Codec.certificate.tree? groundCertificate",
      tree := Ground.Codec.certificate.tree? LexiconsTest.groundCertificate,
      encoded := some (Ground.Codec.certificate.encodeBytes? LexiconsTest.groundCertificate),
      reads := fun value => (Ground.Codec.certificate.read? value).isSome },
    { name := "LexiconsTest.groundJudgment", ref := "inc.compsci.covalence.meta.judgment", file,
      expr := "Ground.Codec.judgment.tree? ⟨Assertions.Expr.top, .atom atom⟩",
      tree := Ground.Codec.judgment.tree? groundJudgment,
      encoded := some (Ground.Codec.judgment.encodeBytes? groundJudgment),
      reads := fun value => (Ground.Codec.judgment.read? value).isSome },
    judgment "annotated" "annotated note" (LexiconsTest.annotated LexiconsTest.note),
    judgment "unknownKey" "inline: judgment fields plus (\"stratum\", 0)"
      (Wire.object Object.Codec.judgmentNsid [("context", context), ("conclusion", conclusion),
        ("stratum", .primitive (.integer (.unsigned 0)))]),
    judgment "missingField" "inline: judgment without conclusion"
      (Wire.object Object.Codec.judgmentNsid [("context", context)]),
    judgment "wrongType" "inline: judgment fields under the proof $type"
      (Wire.object Object.Codec.proofNsid [("context", context), ("conclusion", conclusion)]),
    judgment "badLabels" "annotated { name := some \"swap\", extra := [(\"labels\", text)] }"
      (LexiconsTest.annotated { name := some "swap", extra := [("labels", Wire.text "not a list")] }) ]

/-- `JsonTest`: the term with a link, a lambda and an application. -/
def jsonTest : List Sample :=
  [ { name := "JsonTest.sample", ref := Checker.Schema.termNsid, file := hydrogen ++ "JsonTest.lean",
      expr := "Schema.term.encodeBytes? sample", tree := Checker.Schema.term.tree? JsonTest.sample,
      encoded := some (Checker.Schema.term.encodeBytes? JsonTest.sample), reads := termReads } ]

/-- `Ground/CodecTest`: the ground certificate and claim, and the claim over the bad atom. -/
def groundCodecTest : List Sample :=
  let file := hydrogen ++ "Ground/CodecTest.lean"
  let certificate (name expr : String) (value : Ground.CodecTest.Certificate) : Sample :=
    { name := "Ground.CodecTest." ++ name, ref := "inc.compsci.covalence.meta.proof", file, expr,
      tree := Ground.Codec.certificate.tree? value,
      encoded := some (Ground.Codec.certificate.encodeBytes? value),
      reads := fun value => (Ground.Codec.certificate.read? value).isSome }
  let claim (name expr : String) (value : Assertions.Judgment Atoms.Atom Cid) : Sample :=
    { name := "Ground.CodecTest." ++ name, ref := "inc.compsci.covalence.meta.judgment", file, expr,
      tree := Ground.Codec.judgment.tree? value,
      encoded := some (Ground.Codec.judgment.encodeBytes? value),
      reads := fun value => (Ground.Codec.judgment.read? value).isSome }
  [ certificate "certificate" "Codec.certificate.encodeBytes? certificate"
      Ground.CodecTest.certificate,
    claim "claim" "Codec.judgment.encodeBytes? claim" Ground.CodecTest.claim,
    certificate "assumeQ" "Codec.certificate.encodeBytes? (.assume q)" (.assume Ground.CodecTest.q),
    claim "claimQQ" "Codec.judgment.encodeBytes? ⟨q, q⟩" ⟨Ground.CodecTest.q, Ground.CodecTest.q⟩ ]

/-- BLAKE3/DRISL CID of a block, by Silmaril's array-based BLAKE3. -/
def cidOf (bytes : Bytes) : Except String Cid := do
  let some digest := O256.ofList? (Silmaril.Wasm.Accel.Fast.blake3 bytes.data).toList
    | throw "BLAKE3 digest is not 32 bytes"
  return ⟨.drisl, .blake3, digest⟩

def vector (sample : Sample) : Except String Lean.Json := do
  let some tree := sample.tree | throw s!"{sample.name}: the encoder produced no tree"
  let some block := Wire.normal? tree | throw s!"{sample.name}: the tree is not a normal block"
  let bytes := Block.encode block
  if let some encoded := sample.encoded then
    unless encoded.map Bytes.toList == some bytes.toList do
      throw s!"{sample.name}: encodeBytes? disagrees with the normal block of tree?"
  let cid ← cidOf bytes
  return Lean.Json.mkObj [
    ("name", sample.name), ("ref", sample.ref),
    ("type", (Wire.typeOf? tree).getD ""),
    ("bytes", Silmaril.Wasm.Accel.Fast.toHex bytes.data),
    ("cid", cid.toText),
    ("lexiconValid", validate Lexicons.catalogue sample.ref tree),
    ("silmarilReads", sample.reads tree),
    ("json", match Wire.toJson? tree with | some text => .str text | none => .null),
    ("source", Lean.Json.mkObj [("file", sample.file), ("expr", sample.expr),
      ("checkedEncoder", sample.encoded.isSome)])]

def samples : List Sample := objectCodecTest ++ lexiconsTest ++ jsonTest ++ groundCodecTest

#eval show IO Unit from do
  let some out ← IO.getEnv "WIKI_VECTORS_OUT" | throw (IO.userError "set WIKI_VECTORS_OUT")
  match samples.mapM vector with
  | .error message => throw (IO.userError message)
  | .ok vectors =>
      IO.FS.writeFile out ((Lean.Json.arr vectors.toArray).pretty ++ "\n")
      IO.println s!"wrote {vectors.length} vectors to {out}"

end Silmaril.Prototypes.Covalence.Hydrogen.WikiVectors
