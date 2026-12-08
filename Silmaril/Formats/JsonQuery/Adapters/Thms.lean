module

public import Silmaril.Formats.JsonQuery.Adapters.Defs
public import Silmaril.Formats.JsonQuery.Category.Thms
public import Silmaril.Formats.JsonQuery.Interpreter.Thms
public import Silmaril.Formats.JsonQuery.JqPathSupport.Thms
public import Silmaril.Formats.JsonQuery.Jsonb.Thms
public import Silmaril.Formats.JsonWire.Encoding.Thms
import Silmaril.Proofs.Formats.JsonQuery.Adapters

/-!
# Theorems for `Silmaril.Formats.JsonQuery.Adapters`

Public theorem header for the checked RFC 8259 JSON text and strict SQLite 3.54.1
JSONB format adapters, joint observation separation, restricted-carrier codec
commutation, relational graph agreement, and `jq` observation alignment.

Proofs live in `Silmaril.Proofs.Formats.JsonQuery.Adapters`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.Adapters

open Silmaril.Formats
open Silmaril.Formats.JsonQuery

/-! ## Joint observation separation (decoder failure ≠ missing ≠ JSON `null`) -/

theorem byteObs_decodeFailed_ne_missing {V : Type} :
    (ByteObs.decodeFailed : ByteObs V) ≠ ByteObs.ok .missing :=
  fun h => nomatch h

theorem byteObs_missing_ne_jsonNull :
    (ByteObs.ok .missing : ByteObs WireAst) ≠ ByteObs.ok (.found (.scalar none)) :=
  fun h => nomatch h

theorem byteObs_decodeFailed_ne_jsonNull :
    (ByteObs.decodeFailed : ByteObs WireAst) ≠ ByteObs.ok (.found (.scalar none)) :=
  fun h => nomatch h

theorem optionObs_none_ne_missing {V : Type} :
    (none : Option (PathObs V)) ≠ some .missing :=
  fun h => nomatch h

theorem optionObs_missing_ne_jsonNull :
    (some .missing : Option WirePathObs) ≠ some (.found (.scalar none)) :=
  fun h => nomatch h

theorem byteObs_toOption_ofOption {V : Type} (x : Option (PathObs V)) :
    (ByteObs.ofOption x).toOption = x := by
  cases x <;> rfl

theorem byteObs_ofOption_toOption {V : Type} (x : ByteObs V) :
    ByteObs.ofOption x.toOption = x := by
  cases x <;> rfl

/-! ## Variant-isomorphism preservation (`WireAst` ↔ `Json.Tree.Rfc`) -/

theorem denoteReadPathRfc_wireAstToTree (a : WireAst) (q : JsonPathProfile.ReadPath) :
    denoteReadPathRfc (wireAstToTree a) q = denoteReadPathWire a q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.denoteReadPathRfc_wireAstToTree a q

theorem denoteReadPathWire_treeToWireAst (t : Json.Tree.Rfc) (q : JsonPathProfile.ReadPath) :
    denoteReadPathWire (treeToWireAst t) q = denoteReadPathRfc t q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.denoteReadPathWire_treeToWireAst t q

theorem denoteSqlitePathRfc_wireAstToTree (a : WireAst) (q : Sqlite.JsonPath.Path) :
    denoteSqlitePathRfc (wireAstToTree a) q = denoteSqlitePathWire a q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.denoteSqlitePathRfc_wireAstToTree a q

theorem denoteSqlitePathWire_treeToWireAst (t : Json.Tree.Rfc) (q : Sqlite.JsonPath.Path) :
    denoteSqlitePathWire (treeToWireAst t) q = denoteSqlitePathRfc t q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.denoteSqlitePathWire_treeToWireAst t q

/-! ## Empty-byte decode failure -/

theorem decodeRfcText_empty : decodeRfcText Bytes.empty = none :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeRfcText_empty

theorem decodeStrictJsonb_empty : decodeStrictJsonb Bytes.empty = none :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeStrictJsonb_empty

/-! ## Conditional cross-format round-trip & observation agreement (`JsonbFits`) -/

theorem decodeRfcText_encode (a : WireAst) :
    decodeRfcText (JsonWire.encode a) = some a :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeRfcText_encode a

theorem decodeStrictJsonb_encodeWireAstToStrictJsonb {a : WireAst} (hfits : JsonbFits a) :
    decodeStrictJsonb (encodeWireAstToStrictJsonb a) = some a :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeStrictJsonb_encodeWireAstToStrictJsonb hfits

theorem queryRfcText_encode (a : WireAst) (q : JsonPathProfile.ReadPath) :
    queryRfcText (JsonWire.encode a) q = some (denoteReadPathWire a q) :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryRfcText_encode a q

theorem queryStrictJsonb_encodeWireAstToStrictJsonb {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (encodeWireAstToStrictJsonb a) q = some (denoteReadPathWire a q) :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryStrictJsonb_encodeWireAstToStrictJsonb hfits q

/-- Cross-format agreement on `JsonPathProfile.ReadPath`: for any `WireAst` within
SQLite 3.54.1 depth and `2^32`-byte bounds, querying its RFC 8259 JSON encoding and
its strict SQLite JSONB encoding yield identical `Option WirePathObs`. -/
theorem queryStrictJsonb_encode_eq_queryRfcText_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (encodeWireAstToStrictJsonb a) q = queryRfcText (JsonWire.encode a) q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryStrictJsonb_encode_eq_queryRfcText_encode hfits q

theorem observeStrictJsonb_encode_eq_observeRfcText_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    observeStrictJsonb (encodeWireAstToStrictJsonb a) q = observeRfcText (JsonWire.encode a) q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.observeStrictJsonb_encode_eq_observeRfcText_encode
    hfits q

theorem strictJsonbGraph_encode_iff_rfcTextGraph_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph (encodeWireAstToStrictJsonb a) q o ↔
      rfcTextGraph (JsonWire.encode a) q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbGraph_encode_iff_rfcTextGraph_encode
    hfits q o

theorem querySqliteStrictJsonb_encode_eq_querySqliteRfcText_encode {a : WireAst}
    (hfits : JsonbFits a) (q : Sqlite.JsonPath.Path) :
    querySqliteStrictJsonb (encodeWireAstToStrictJsonb a) q =
      querySqliteRfcText (JsonWire.encode a) q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.querySqliteStrictJsonb_encode_eq_querySqliteRfcText_encode
    hfits q

/-! ## Exact decoding squares and relational graph commutation -/

/-- Exact decoding square on the restricted carrier `BoundedRfcTextBytes`:
preserves both decode success and decode failure. -/
theorem decodeStrictJsonb_boundedTextToJsonb (b : BoundedRfcTextBytes) :
    decodeStrictJsonb (boundedTextToJsonb b) = decodeRfcText b.bytes :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeStrictJsonb_boundedTextToJsonb b

theorem queryStrictJsonb_boundedTextToJsonb (b : BoundedRfcTextBytes)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (boundedTextToJsonb b) q = queryRfcText b.bytes q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryStrictJsonb_boundedTextToJsonb b q

theorem strictJsonbGraph_boundedTextToJsonb (b : BoundedRfcTextBytes)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph (boundedTextToJsonb b) q o ↔ rfcTextGraph b.bytes q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbGraph_boundedTextToJsonb b q o

/-- Unconditional decoding square from strict SQLite JSONB bytes to RFC 8259 JSON text bytes. -/
theorem decodeRfcText_jsonbToRfcText (b : Bytes) :
    decodeRfcText (jsonbToRfcText b) = decodeStrictJsonb b :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeRfcText_jsonbToRfcText b

theorem queryRfcText_jsonbToRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) :
    queryRfcText (jsonbToRfcText b) q = queryStrictJsonb b q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryRfcText_jsonbToRfcText b q

theorem rfcTextGraph_jsonbToRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    rfcTextGraph (jsonbToRfcText b) q o ↔ strictJsonbGraph b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.rfcTextGraph_jsonbToRfcText b q o

/-- Unconditional canonical JSONB header-normalization invariance. -/
theorem decodeStrictJsonb_reencodeStrictJsonb (b : Bytes) :
    decodeStrictJsonb (reencodeStrictJsonb b) = decodeStrictJsonb b :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.decodeStrictJsonb_reencodeStrictJsonb b

theorem queryStrictJsonb_reencodeStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (reencodeStrictJsonb b) q = queryStrictJsonb b q :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.queryStrictJsonb_reencodeStrictJsonb b q

theorem strictJsonbGraph_reencodeStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath)
    (o : WirePathObs) :
    strictJsonbGraph (reencodeStrictJsonb b) q o ↔ strictJsonbGraph b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbGraph_reencodeStrictJsonb b q o

/-! ## Relational graph characterizations and `jq` observation agreement -/

theorem rfcTextGraph_iff (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    rfcTextGraph b q o ↔ ∃ a, decodeRfcText b = some a ∧ denoteReadPathWire a q = o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.rfcTextGraph_iff b q o

theorem strictJsonbGraph_iff (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph b q o ↔ ∃ a, decodeStrictJsonb b = some a ∧ denoteReadPathWire a q = o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbGraph_iff b q o

theorem rfcTextGraph_functional {b : Bytes} {q : JsonPathProfile.ReadPath}
    {o₁ o₂ : WirePathObs} (h₁ : rfcTextGraph b q o₁) (h₂ : rfcTextGraph b q o₂) :
    o₁ = o₂ :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.rfcTextGraph_functional h₁ h₂

theorem strictJsonbGraph_functional {b : Bytes} {q : JsonPathProfile.ReadPath}
    {o₁ o₂ : WirePathObs} (h₁ : strictJsonbGraph b q o₁) (h₂ : strictJsonbGraph b q o₂) :
    o₁ = o₂ :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbGraph_functional h₁ h₂

theorem jq_of_denoteReadPathWire_found {a target : WireAst} {q : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode a)
    (h : denoteReadPathWire a q = .found target)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
    Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.jq_of_denoteReadPathWire_found hsc h env

theorem jq_of_rfcTextGraph_found {b : Bytes} {q : JsonPathProfile.ReadPath} {target : WireAst}
    (hgraph : rfcTextGraph b q (.found target))
    (hsc : ∀ a, decodeRfcText b = some a → AllKeysScalarUnicode a)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    ∃ a, decodeRfcText b = some a ∧
      Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
      Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.jq_of_rfcTextGraph_found hgraph hsc env

theorem jq_of_strictJsonbGraph_found {b : Bytes} {q : JsonPathProfile.ReadPath} {target : WireAst}
    (hgraph : strictJsonbGraph b q (.found target))
    (hsc : ∀ a, decodeStrictJsonb b = some a → AllKeysScalarUnicode a)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    ∃ a, decodeStrictJsonb b = some a ∧
      Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
      Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.jq_of_strictJsonbGraph_found hgraph hsc env

/-! ## `JsonVariant` isomorphism and `JsonFormat` morphisms -/

open CategoryTheory

/-- Variant morphism `WireAst → Json.Tree.Rfc` preserving every `ReadPath` observation. -/
def wireToRfcTreeVariantHom : wireReadPathVariant ⟶ rfcTreeReadPathVariant :=
  ⟨wireAstToTree, denoteReadPathRfc_wireAstToTree⟩

/-- Inverse variant morphism `Json.Tree.Rfc → WireAst` preserving every `ReadPath` observation. -/
def rfcTreeToWireVariantHom : rfcTreeReadPathVariant ⟶ wireReadPathVariant :=
  ⟨treeToWireAst, denoteReadPathWire_treeToWireAst⟩

/-- Lossless isomorphism between `wireReadPathVariant` and `rfcTreeReadPathVariant` in
`JsonVariant JsonPathProfile.ReadPath WirePathObs`. -/
def wireToRfcTreeVariantIso : wireReadPathVariant ≅ rfcTreeReadPathVariant where
  hom := wireToRfcTreeVariantHom
  inv := rfcTreeToWireVariantHom
  hom_inv_id := JsonVariant.hom_ext (funext treeToWireAst_wireAstToTree)
  inv_hom_id := JsonVariant.hom_ext (funext wireAstToTree_treeToWireAst)

/-- Canonical inclusion of the bounded RFC 8259 JSON text format into the unrestricted
RFC 8259 JSON text format. -/
def boundedRfcTextIncl : boundedRfcTextFormat ⟶ rfcTextFormat :=
  rfcTextFormat.comapHom BoundedRfcTextBytes.bytes

/-- Checked format morphism from bounded RFC 8259 JSON text to strict SQLite 3.54.1 JSONB.
Uses the restricted carrier `BoundedRfcTextBytes` rather than claiming an unbounded
global morphism. -/
def boundedTextToJsonbHom : boundedRfcTextFormat ⟶ strictJsonbFormat where
  onBytes := boundedTextToJsonb
  onVariant := 𝟙 wireReadPathVariant
  decode_onBytes b := (decodeStrictJsonb_boundedTextToJsonb b).trans Option.map_id'.symm

/-- Unconditional format morphism from strict SQLite 3.54.1 JSONB to RFC 8259 JSON text
(via `JsonWire.encode` and `JsonWire.parse_encode`). -/
def jsonbToRfcTextHom : strictJsonbFormat ⟶ rfcTextFormat where
  onBytes := jsonbToRfcText
  onVariant := 𝟙 wireReadPathVariant
  decode_onBytes b := (decodeRfcText_jsonbToRfcText b).trans Option.map_id'.symm

/-- Unconditional canonical JSONB header-normalization endomorphism on `strictJsonbFormat`. -/
def reencodeStrictJsonbHom : strictJsonbFormat ⟶ strictJsonbFormat where
  onBytes := reencodeStrictJsonb
  onVariant := 𝟙 wireReadPathVariant
  decode_onBytes b := (decodeStrictJsonb_reencodeStrictJsonb b).trans Option.map_id'.symm

/-- Generic relational-graph characterization for any `JsonFormat Q O`. -/
theorem formatGraph_iff {Q O : Type} (F : JsonFormat Q O) (b : F.Bytes) (q : Q) (o : O) :
    formatGraph F b q o ↔ ∃ a, F.decode b = some a ∧ F.variant.denote a q = o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatGraph_iff F b q o

/-- Every format's induced relational graph is functional (deterministic). -/
theorem formatGraph_functional {Q O : Type} (F : JsonFormat Q O) {b : F.Bytes} {q : Q}
    {o₁ o₂ : O} (h₁ : formatGraph F b q o₁) (h₂ : formatGraph F b q o₂) :
    o₁ = o₂ :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatGraph_functional F h₁ h₂

/-- Every format morphism `f : F ⟶ G` commutes with the induced relational interpreter graph. -/
theorem formatGraph_onBytes {Q O : Type} {F G : JsonFormat Q O} (f : F ⟶ G)
    (b : F.Bytes) (q : Q) (o : O) :
    formatGraph G (f.onBytes b) q o ↔ formatGraph F b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatGraph_onBytes f b q o

/-! ## `Interpreter` (`PartialInterp` / `RelInterp` lattice) bridge -/

/-- Exact graph characterization of `formatToRel F : Interpreter.RelInterp F.Bytes Q O`. -/
theorem formatToRel_iff {Q O : Type} (F : JsonFormat Q O) (b : F.Bytes) (q : Q) (o : O) :
    formatToRel F b q o ↔ ∃ a, F.decode b = some a ∧ F.variant.denote a q = o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatToRel_iff F b q o

/-- Every format's relational interpreter graph is functional (`RelInterp.Functional`). -/
theorem formatToRel_functional {Q O : Type} (F : JsonFormat Q O) :
    (formatToRel F).Functional :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatToRel_functional F

/-- Every format morphism `f : F ⟶ G` commutes with `formatToRel`. -/
theorem formatToRel_onBytes {Q O : Type} {F G : JsonFormat Q O} (f : F ⟶ G)
    (b : F.Bytes) (q : Q) (o : O) :
    formatToRel G (f.onBytes b) q o ↔ formatToRel F b q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.formatToRel_onBytes f b q o

/-- Cross-format agreement in `Interpreter.RelInterp Bytes ReadPath WirePathObs` for any
`WireAst` within SQLite 3.54.1 depth and `2^32`-byte bounds. -/
theorem strictJsonbRel_encode_iff_rfcTextRel_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbRel (encodeWireAstToStrictJsonb a) q o ↔
      rfcTextRel (JsonWire.encode a) q o :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.strictJsonbRel_encode_iff_rfcTextRel_encode hfits q o

/-! ## `JqPathSupport` cross-format commuting diagrams -/

/-- Canonical inclusion of `boundedRfcTextObsFormat` into `rfcTextObsFormat`. -/
def boundedRfcTextObsIncl : boundedRfcTextObsFormat ⟶ rfcTextObsFormat :=
  rfcTextObsFormat.comapHom BoundedRfcTextBytes.bytes

/-- Restricted-carrier format morphism from bounded RFC 8259 JSON text to strict SQLite JSONB
in `JsonFormat ReadPath JqPathSupport.Obs`. -/
def boundedTextToJsonbObsHom : boundedRfcTextObsFormat ⟶ strictJsonbObsFormat where
  onBytes := boundedTextToJsonb
  onVariant := 𝟙 JqPathSupport.pathVariant
  decode_onBytes b := (decodeStrictJsonb_boundedTextToJsonb b).trans Option.map_id'.symm

/-- Unconditional format morphism from strict SQLite JSONB to RFC 8259 JSON text
in `JsonFormat ReadPath JqPathSupport.Obs`. -/
def jsonbToRfcTextObsHom : strictJsonbObsFormat ⟶ rfcTextObsFormat where
  onBytes := jsonbToRfcText
  onVariant := 𝟙 JqPathSupport.pathVariant
  decode_onBytes b := (decodeRfcText_jsonbToRfcText b).trans Option.map_id'.symm

/-- Unconditional canonical JSONB header-normalization endomorphism
in `JsonFormat ReadPath JqPathSupport.Obs`. -/
def reencodeStrictJsonbObsHom : strictJsonbObsFormat ⟶ strictJsonbObsFormat where
  onBytes := reencodeStrictJsonb
  onVariant := 𝟙 JqPathSupport.pathVariant
  decode_onBytes b := (decodeStrictJsonb_reencodeStrictJsonb b).trans Option.map_id'.symm

/-- Lifted finite-support `jq` format morphism: bounded RFC 8259 JSON text → strict SQLite JSONB. -/
def boundedTextToJsonbJqHom :
    JqPathSupport.liftFormat boundedRfcTextObsFormat ⟶
      JqPathSupport.liftFormat strictJsonbObsFormat :=
  JqPathSupport.liftFormatHom boundedTextToJsonbObsHom

/-- Lifted finite-support `jq` format morphism: strict SQLite JSONB → RFC 8259 JSON text. -/
def jsonbToRfcTextJqHom :
    JqPathSupport.liftFormat strictJsonbObsFormat ⟶
      JqPathSupport.liftFormat rfcTextObsFormat :=
  JqPathSupport.liftFormatHom jsonbToRfcTextObsHom

/-- Lifted finite-support `jq` endomorphism: canonical JSONB header normalization. -/
def reencodeStrictJsonbJqHom :
    JqPathSupport.liftFormat strictJsonbObsFormat ⟶
      JqPathSupport.liftFormat strictJsonbObsFormat :=
  JqPathSupport.liftFormatHom reencodeStrictJsonbObsHom

/-- Every finite-support `JqPathSupport.Prog` agrees across `boundedTextToJsonb`. -/
theorem jq_boundedTextToJsonb_query (b : BoundedRfcTextBytes) (P : JqPathSupport.Prog) :
    (JqPathSupport.liftFormat strictJsonbObsFormat).query (boundedTextToJsonb b) P =
      (JqPathSupport.liftFormat boundedRfcTextObsFormat).query b P :=
  JsonFormat.Hom.query_onBytes boundedTextToJsonbJqHom b P

/-- Every finite-support `JqPathSupport.Prog` agrees across `jsonbToRfcText`. -/
theorem jq_jsonbToRfcText_query (b : Bytes) (P : JqPathSupport.Prog) :
    (JqPathSupport.liftFormat rfcTextObsFormat).query (jsonbToRfcText b) P =
      (JqPathSupport.liftFormat strictJsonbObsFormat).query b P :=
  JsonFormat.Hom.query_onBytes jsonbToRfcTextJqHom b P

/-- Every finite-support `JqPathSupport.Prog` is invariant under canonical JSONB re-encoding. -/
theorem jq_reencodeStrictJsonb_query (b : Bytes) (P : JqPathSupport.Prog) :
    (JqPathSupport.liftFormat strictJsonbObsFormat).query (reencodeStrictJsonb b) P =
      (JqPathSupport.liftFormat strictJsonbObsFormat).query b P :=
  JsonFormat.Hom.query_onBytes reencodeStrictJsonbJqHom b P

/-- Relational interpreter graph agreement for finite-support `JqPathSupport.Prog` across
`boundedTextToJsonb`. -/
theorem jq_boundedTextToJsonb_rel (b : BoundedRfcTextBytes) (P : JqPathSupport.Prog)
    (out : JqPathSupport.Out) :
    formatToRel (JqPathSupport.liftFormat strictJsonbObsFormat) (boundedTextToJsonb b) P out ↔
      formatToRel (JqPathSupport.liftFormat rfcTextObsFormat) b.bytes P out :=
  formatToRel_onBytes boundedTextToJsonbJqHom b P out

/-- Cross-format `JqPathSupport` + `Jq.eval` agreement across `boundedTextToJsonb`:
under `AllKeysScalarUnicode doc` and `P.AllReach doc` (every scheduled read reaches a
value, including present JSON `null`), both lifted formats and `Jq.eval env P.toExpr doc`
produce the exact same output list `vs`. Outside `AllReach`, no `jq` agreement is claimed
(adapters report `.miss` / `.invalid` while `jq` returns `null` on misses and is last-wins
on duplicate keys). -/
theorem jq_eval_strictJsonb_eq_rfcText_of_allReach
    {b : BoundedRfcTextBytes} {doc : WireAst} {P : JqPathSupport.Prog}
    (hdec : decodeRfcText b.bytes = some doc)
    (hsc : AllKeysScalarUnicode doc)
    (hreach : P.AllReach doc)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    decodeStrictJsonb (boundedTextToJsonb b) = some doc ∧
    ∃ vs,
      (JqPathSupport.liftFormat strictJsonbObsFormat).query (boundedTextToJsonb b) P =
        some (.ok vs) ∧
      (JqPathSupport.liftFormat rfcTextObsFormat).query b.bytes P = some (.ok vs) ∧
      Jq.eval env P.toExpr doc = Jq.Outcome.ok vs :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.jq_eval_strictJsonb_eq_rfcText_of_allReach
    hdec hsc hreach env

/-- Cross-format `JqPathSupport` + `Jq.eval` agreement across `jsonbToRfcText`
under `AllKeysScalarUnicode doc` and `P.AllReach doc`. -/
theorem jq_eval_rfcText_eq_strictJsonb_of_allReach
    {b : Bytes} {doc : WireAst} {P : JqPathSupport.Prog}
    (hdec : decodeStrictJsonb b = some doc)
    (hsc : AllKeysScalarUnicode doc)
    (hreach : P.AllReach doc)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    decodeRfcText (jsonbToRfcText b) = some doc ∧
    ∃ vs,
      (JqPathSupport.liftFormat rfcTextObsFormat).query (jsonbToRfcText b) P = some (.ok vs) ∧
      (JqPathSupport.liftFormat strictJsonbObsFormat).query b P = some (.ok vs) ∧
      Jq.eval env P.toExpr doc = Jq.Outcome.ok vs :=
  Silmaril.Proofs.Formats.JsonQuery.Adapters.jq_eval_rfcText_eq_strictJsonb_of_allReach
    hdec hsc hreach env

end Silmaril.Formats.JsonQuery.Adapters
