module

public import Silmaril.Formats.JsonQuery.Adapters.Defs
public import Silmaril.Formats.JsonQuery.Category.Thms
public import Silmaril.Formats.JsonQuery.Interpreter.Thms
public import Silmaril.Formats.JsonQuery.JqPathSupport.Thms
public import Silmaril.Formats.JsonQuery.Jsonb.Thms
public import Silmaril.Formats.JsonWire.Encoding.Thms

/-!
# Proofs for `Silmaril.Formats.JsonQuery.Adapters`

Proves:
1. Variant-isomorphism preservation across `wireAstToTree` / `treeToWireAst`.
2. Empty-byte decode failure for both `decodeRfcText` and `decodeStrictJsonb`.
3. Bounded cross-format round-trip and observation agreement between RFC 8259 JSON text
   (`JsonWire.encode`) and strict SQLite 3.54.1 JSONB (`encodeWireAstToStrictJsonb`).
4. Exact decoding squares and relational graph commutation for:
   * `boundedTextToJsonb : BoundedRfcTextBytes → Bytes` (restricted carrier),
   * `jsonbToRfcText : Bytes → Bytes` (unconditional strict JSONB → RFC 8259 JSON text),
   * `reencodeStrictJsonb : Bytes → Bytes` (unconditional canonical JSONB normalization).
5. Relational graph characterizations and `jq` observation agreement for singular `ReadPath`s.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery.Adapters

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.Adapters

/-! ## 1. Variant-isomorphism preservation -/

theorem denoteReadPathRfc_wireAstToTree (a : WireAst) (q : JsonPathProfile.ReadPath) :
    denoteReadPathRfc (wireAstToTree a) q = denoteReadPathWire a q := by
  simp [denoteReadPathRfc, treeToWireAst_wireAstToTree]

theorem denoteReadPathWire_treeToWireAst (t : Json.Tree.Rfc) (q : JsonPathProfile.ReadPath) :
    denoteReadPathWire (treeToWireAst t) q = denoteReadPathRfc t q :=
  rfl

theorem denoteSqlitePathRfc_wireAstToTree (a : WireAst) (q : Sqlite.JsonPath.Path) :
    denoteSqlitePathRfc (wireAstToTree a) q = denoteSqlitePathWire a q := by
  simp [denoteSqlitePathRfc, treeToWireAst_wireAstToTree]

theorem denoteSqlitePathWire_treeToWireAst (t : Json.Tree.Rfc) (q : Sqlite.JsonPath.Path) :
    denoteSqlitePathWire (treeToWireAst t) q = denoteSqlitePathRfc t q :=
  rfl

/-! ## 2. Empty-byte decode failure -/

theorem decodeRfcText_empty : decodeRfcText Bytes.empty = none := by
  cbv

theorem decodeStrictJsonb_empty : decodeStrictJsonb Bytes.empty = none := by
  cbv

/-! ## 3. Round-trip and cross-format agreement on `WireAst` -/

theorem decodeRfcText_encode (a : WireAst) :
    decodeRfcText (JsonWire.encode a) = some a :=
  JsonWire.parse_encode a

theorem decodeStrictJsonb_encodeWireAstToStrictJsonb {a : WireAst} (hfits : JsonbFits a) :
    decodeStrictJsonb (encodeWireAstToStrictJsonb a) = some a := by
  simp only [decodeStrictJsonb, encodeWireAstToStrictJsonb]
  rw [Jsonb.decodeJsonbToRfcTree?_encodeRfcTreeToJsonb hfits.1 hfits.2]
  simp [treeToWireAst_wireAstToTree]

theorem queryRfcText_encode (a : WireAst) (q : JsonPathProfile.ReadPath) :
    queryRfcText (JsonWire.encode a) q = some (denoteReadPathWire a q) := by
  simp [queryRfcText, decodeRfcText_encode]

theorem queryStrictJsonb_encodeWireAstToStrictJsonb {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (encodeWireAstToStrictJsonb a) q = some (denoteReadPathWire a q) := by
  simp [queryStrictJsonb, decodeStrictJsonb_encodeWireAstToStrictJsonb hfits]

theorem queryStrictJsonb_encode_eq_queryRfcText_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (encodeWireAstToStrictJsonb a) q = queryRfcText (JsonWire.encode a) q := by
  rw [queryStrictJsonb_encodeWireAstToStrictJsonb hfits, queryRfcText_encode]

theorem observeStrictJsonb_encode_eq_observeRfcText_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) :
    observeStrictJsonb (encodeWireAstToStrictJsonb a) q = observeRfcText (JsonWire.encode a) q := by
  simp [observeStrictJsonb, observeRfcText, queryStrictJsonb_encode_eq_queryRfcText_encode hfits]

theorem strictJsonbGraph_encode_iff_rfcTextGraph_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph (encodeWireAstToStrictJsonb a) q o ↔
      rfcTextGraph (JsonWire.encode a) q o := by
  simp [strictJsonbGraph, rfcTextGraph, relOfPartial,
    queryStrictJsonb_encode_eq_queryRfcText_encode hfits]

theorem querySqliteStrictJsonb_encode_eq_querySqliteRfcText_encode {a : WireAst}
    (hfits : JsonbFits a) (q : Sqlite.JsonPath.Path) :
    querySqliteStrictJsonb (encodeWireAstToStrictJsonb a) q =
      querySqliteRfcText (JsonWire.encode a) q := by
  simp [querySqliteStrictJsonb, querySqliteRfcText,
    decodeStrictJsonb_encodeWireAstToStrictJsonb hfits, decodeRfcText_encode]

/-! ## 4. Exact decoding squares and graph commutation -/

theorem decodeStrictJsonb_boundedTextToJsonb (b : BoundedRfcTextBytes) :
    decodeStrictJsonb (boundedTextToJsonb b) = decodeRfcText b.bytes := by
  unfold boundedTextToJsonb decodeRfcText
  cases h : JsonWire.parse? b.bytes with
  | none => exact decodeStrictJsonb_empty
  | some a => exact decodeStrictJsonb_encodeWireAstToStrictJsonb (b.fits a h)

theorem queryStrictJsonb_boundedTextToJsonb (b : BoundedRfcTextBytes)
    (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (boundedTextToJsonb b) q = queryRfcText b.bytes q := by
  simp [queryStrictJsonb, queryRfcText, decodeStrictJsonb_boundedTextToJsonb]

theorem strictJsonbGraph_boundedTextToJsonb (b : BoundedRfcTextBytes)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph (boundedTextToJsonb b) q o ↔ rfcTextGraph b.bytes q o := by
  simp [strictJsonbGraph, rfcTextGraph, relOfPartial, queryStrictJsonb_boundedTextToJsonb]

theorem decodeRfcText_jsonbToRfcText (b : Bytes) :
    decodeRfcText (jsonbToRfcText b) = decodeStrictJsonb b := by
  unfold jsonbToRfcText
  cases h : decodeStrictJsonb b with
  | none => exact decodeRfcText_empty
  | some a => exact decodeRfcText_encode a

theorem queryRfcText_jsonbToRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) :
    queryRfcText (jsonbToRfcText b) q = queryStrictJsonb b q := by
  simp [queryRfcText, queryStrictJsonb, decodeRfcText_jsonbToRfcText]

theorem rfcTextGraph_jsonbToRfcText (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    rfcTextGraph (jsonbToRfcText b) q o ↔ strictJsonbGraph b q o := by
  simp [rfcTextGraph, strictJsonbGraph, relOfPartial, queryRfcText_jsonbToRfcText]

theorem decodeStrictJsonb_reencodeStrictJsonb (b : Bytes) :
    decodeStrictJsonb (reencodeStrictJsonb b) = decodeStrictJsonb b := by
  unfold reencodeStrictJsonb
  cases hd : Sqlite.Jsonb.decode b with
  | error _ => rfl
  | ok n =>
    have hid : Sqlite.Jsonb.decode (Sqlite.Jsonb.encode n) = .ok n :=
      (Sqlite.Jsonb.decode_encode_idempotent hd).1
    simp [decodeStrictJsonb, Jsonb.decodeJsonbToRfcTree?, Sqlite.Jsonb.decode?, hd, hid]

theorem queryStrictJsonb_reencodeStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath) :
    queryStrictJsonb (reencodeStrictJsonb b) q = queryStrictJsonb b q := by
  simp [queryStrictJsonb, decodeStrictJsonb_reencodeStrictJsonb]

theorem strictJsonbGraph_reencodeStrictJsonb (b : Bytes) (q : JsonPathProfile.ReadPath)
    (o : WirePathObs) :
    strictJsonbGraph (reencodeStrictJsonb b) q o ↔ strictJsonbGraph b q o := by
  simp [strictJsonbGraph, relOfPartial, queryStrictJsonb_reencodeStrictJsonb]

/-! ## 5. Relational graph characterizations and `jq` observation agreement -/

theorem rfcTextGraph_iff (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    rfcTextGraph b q o ↔ ∃ a, decodeRfcText b = some a ∧ denoteReadPathWire a q = o := by
  simp only [rfcTextGraph, relOfPartial, queryRfcText, Option.map_eq_some_iff]

theorem strictJsonbGraph_iff (b : Bytes) (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbGraph b q o ↔ ∃ a, decodeStrictJsonb b = some a ∧ denoteReadPathWire a q = o := by
  simp only [strictJsonbGraph, relOfPartial, queryStrictJsonb, Option.map_eq_some_iff]

theorem rfcTextGraph_functional {b : Bytes} {q : JsonPathProfile.ReadPath}
    {o₁ o₂ : WirePathObs} (h₁ : rfcTextGraph b q o₁) (h₂ : rfcTextGraph b q o₂) :
    o₁ = o₂ := by
  have h : some o₁ = some o₂ := h₁.symm.trans h₂
  exact Option.some.inj h

theorem strictJsonbGraph_functional {b : Bytes} {q : JsonPathProfile.ReadPath}
    {o₁ o₂ : WirePathObs} (h₁ : strictJsonbGraph b q o₁) (h₂ : strictJsonbGraph b q o₂) :
    o₁ = o₂ := by
  have h : some o₁ = some o₂ := h₁.symm.trans h₂
  exact Option.some.inj h

private theorem resolve_eq_ok_some_of_denoteReadPathWire_found
    {a target : WireAst} {q : JsonPathProfile.ReadPath}
    (h : denoteReadPathWire a q = .found target) :
    JsonPathProfile.resolve a q = .ok (some target) := by
  unfold denoteReadPathWire PathObs.ofLookup at h
  cases hr : JsonPathProfile.resolve a q with
  | error e => simp [hr] at h
  | ok opt =>
    cases opt with
    | none => simp [hr] at h
    | some v =>
      simp [hr] at h
      subst h
      rfl

theorem jq_of_denoteReadPathWire_found {a target : WireAst} {q : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode a)
    (h : denoteReadPathWire a q = .found target)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
    Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target := by
  have hres := resolve_eq_ok_some_of_denoteReadPathWire_found h
  exact ⟨jq_eval_of_readPath_resolve_some hsc hres env,
    jq_getPath_of_readPath_resolve_some hsc hres⟩

theorem jq_of_rfcTextGraph_found {b : Bytes} {q : JsonPathProfile.ReadPath} {target : WireAst}
    (hgraph : rfcTextGraph b q (.found target))
    (hsc : ∀ a, decodeRfcText b = some a → AllKeysScalarUnicode a)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    ∃ a, decodeRfcText b = some a ∧
      Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
      Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target := by
  rcases (rfcTextGraph_iff b q (.found target)).mp hgraph with ⟨a, hdec, hden⟩
  exact ⟨a, hdec, jq_of_denoteReadPathWire_found (hsc a hdec) hden env⟩

theorem jq_of_strictJsonbGraph_found {b : Bytes} {q : JsonPathProfile.ReadPath} {target : WireAst}
    (hgraph : strictJsonbGraph b q (.found target))
    (hsc : ∀ a, decodeStrictJsonb b = some a → AllKeysScalarUnicode a)
    (env : Jq.Env WireAst := Jq.Env.empty) :
    ∃ a, decodeStrictJsonb b = some a ∧
      Jq.eval env (readPathToJqExpr q) a = Jq.Outcome.pure target ∧
      Jq.getPath a (readPathToJqPath q) = Jq.Outcome.pure target := by
  rcases (strictJsonbGraph_iff b q (.found target)).mp hgraph with ⟨a, hdec, hden⟩
  exact ⟨a, hdec, jq_of_denoteReadPathWire_found (hsc a hdec) hden env⟩

/-! ## 6. Category-level morphisms and generic `formatGraph` laws -/

open CategoryTheory

theorem formatGraph_iff {Q O : Type} (F : JsonFormat Q O) (b : F.Bytes) (q : Q) (o : O) :
    formatGraph F b q o ↔ ∃ a, F.decode b = some a ∧ F.variant.denote a q = o := by
  simp only [formatGraph, relOfPartial, JsonFormat.query, Option.map_eq_some_iff]

theorem formatGraph_functional {Q O : Type} (F : JsonFormat Q O) {b : F.Bytes} {q : Q}
    {o₁ o₂ : O} (h₁ : formatGraph F b q o₁) (h₂ : formatGraph F b q o₂) :
    o₁ = o₂ :=
  Option.some.inj (h₁.symm.trans h₂)

theorem formatGraph_onBytes {Q O : Type} {F G : JsonFormat Q O} (f : F ⟶ G)
    (b : F.Bytes) (q : Q) (o : O) :
    formatGraph G (f.onBytes b) q o ↔ formatGraph F b q o := by
  simp only [formatGraph, relOfPartial, JsonFormat.Hom.query_onBytes]

/-! ## 7. `Interpreter` (`PartialInterp` / `RelInterp`) bridge laws -/

theorem formatToRel_iff {Q O : Type} (F : JsonFormat Q O) (b : F.Bytes) (q : Q) (o : O) :
    formatToRel F b q o ↔ ∃ a, F.decode b = some a ∧ F.variant.denote a q = o := by
  simp only [formatToRel, formatToPartial, Interpreter.PartialInterp.graph_apply,
    Interpreter.PartialInterp.run_of, JsonFormat.query, Option.map_eq_some_iff]

theorem formatToRel_functional {Q O : Type} (F : JsonFormat Q O) :
    (formatToRel F).Functional :=
  Interpreter.PartialInterp.graph_functional (formatToPartial F)

theorem formatToRel_onBytes {Q O : Type} {F G : JsonFormat Q O} (f : F ⟶ G)
    (b : F.Bytes) (q : Q) (o : O) :
    formatToRel G (f.onBytes b) q o ↔ formatToRel F b q o := by
  simp only [formatToRel, formatToPartial, Interpreter.PartialInterp.graph_apply,
    Interpreter.PartialInterp.run_of, JsonFormat.Hom.query_onBytes]

theorem strictJsonbRel_encode_iff_rfcTextRel_encode {a : WireAst} (hfits : JsonbFits a)
    (q : JsonPathProfile.ReadPath) (o : WirePathObs) :
    strictJsonbRel (encodeWireAstToStrictJsonb a) q o ↔
      rfcTextRel (JsonWire.encode a) q o :=
  strictJsonbGraph_encode_iff_rfcTextGraph_encode hfits q o

/-! ## 8. Cross-format `JqPathSupport` + `Jq.eval` commuting theorems (under `AllReach`) -/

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
      Jq.eval env P.toExpr doc = Jq.Outcome.ok vs := by
  have hjb : decodeStrictJsonb (boundedTextToJsonb b) = some doc := by
    rw [decodeStrictJsonb_boundedTextToJsonb b, hdec]
  rcases JqPathSupport.eval_toExpr_of_allReach hsc hreach env with ⟨vs, hout, heval⟩
  refine ⟨hjb, vs, ?_, ?_, heval⟩
  · simp [JqPathSupport.liftFormat, JqPathSupport.liftVariant, JsonFormat.query,
      strictJsonbObsFormat, hjb, JqPathSupport.pathVariant, ← JqPathSupport.observe, hout]
  · simp [JqPathSupport.liftFormat, JqPathSupport.liftVariant, JsonFormat.query,
      rfcTextObsFormat, hdec, JqPathSupport.pathVariant, ← JqPathSupport.observe, hout]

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
      Jq.eval env P.toExpr doc = Jq.Outcome.ok vs := by
  have htxt : decodeRfcText (jsonbToRfcText b) = some doc := by
    rw [decodeRfcText_jsonbToRfcText b, hdec]
  rcases JqPathSupport.eval_toExpr_of_allReach hsc hreach env with ⟨vs, hout, heval⟩
  refine ⟨htxt, vs, ?_, ?_, heval⟩
  · simp [JqPathSupport.liftFormat, JqPathSupport.liftVariant, JsonFormat.query,
      rfcTextObsFormat, htxt, JqPathSupport.pathVariant, ← JqPathSupport.observe, hout]
  · simp [JqPathSupport.liftFormat, JqPathSupport.liftVariant, JsonFormat.query,
      strictJsonbObsFormat, hdec, JqPathSupport.pathVariant, ← JqPathSupport.observe, hout]

end Silmaril.Proofs.Formats.JsonQuery.Adapters
