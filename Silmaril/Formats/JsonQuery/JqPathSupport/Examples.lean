module

public import Silmaril.Formats.JsonQuery.JqPathSupport.Thms
public import Mathlib.Data.Finset.Card
meta import Silmaril.Formats.JsonQuery.JqPathSupport.Defs

/-!
# Checked examples for `Silmaril.Formats.JsonQuery.JqPathSupport`

The sample document is
`{"user":{"name":"ada","tags":["x","y","z"]},"n":null,"dup":1,"dup":2}`.

1. Output order and repetitions follow the read schedule, not the finite support.
2. A comma stream, an array collection and an object projection agree with `Jq.eval`
   through `eval_toExpr_of_outputs_ok`, and with `jq` source filters run on the bytes.
3. Present `null`, a miss and an invalid (duplicate-key) lookup are three different
   observations, while `jq` answers `null`, `null` and the last duplicate: the agreement
   theorem applies only to the first.
4. Decoding: text and bytes formats give the same outputs; malformed bytes fail on both
   sides of the square.
5. Categories: a path-observation morphism to `Json.Tree.Rfc` preserves every output.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.JqPathSupport.Examples

open CategoryTheory
open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.JqPathSupport

/-! ## The sample document -/

def str (s : String) : Doc := .scalar (some (.string (JsonWire.stringUnits s)))
def num (n : Nat) : Doc := .scalar (some (.number ⟨false, n, 0⟩))
def null : Doc := .scalar none

def obj (kvs : List (String × Doc)) : Doc :=
  .map (wireMapOfEntries (kvs.map fun kv => (JsonWire.stringUnits kv.1, kv.2)))

def arr (xs : List Doc) : Doc := .list (wireListOfList xs)

def sampleDoc : Doc :=
  obj [("user", obj [("name", str "ada"), ("tags", arr [str "x", str "y", str "z"])]),
    ("n", null), ("dup", num 1), ("dup", num 2)]

def sampleText : String :=
  "{\"user\":{\"name\":\"ada\",\"tags\":[\"x\",\"y\",\"z\"]},\"n\":null,\"dup\":1,\"dup\":2}"

def sampleBytes : Bytes := ⟨sampleText.toUTF8⟩

set_option maxRecDepth 8192 in
theorem parse_sampleBytes : parseWireBytes sampleBytes = .ok sampleDoc := by cbv

set_option maxRecDepth 8192 in
theorem sampleDoc_scalarUnicode : AllKeysScalarUnicode sampleDoc := by
  simp only [sampleDoc, obj, arr, str, num, null, List.map, wireMapOfEntries, wireListOfList,
    AllKeysScalarUnicode, and_true]
  decide

/-! ## Read paths -/

def key (k : String) : JsonPathProfile.ReadStep := .absolute (.key k)

/-- `.user.name` -/
def namePath : JsonPathProfile.ReadPath := [key "user", key "name"]
/-- `.user.tags[-1]`, the end-relative SQLite `$.user.tags[#-1]` / RFC 9535 `$.user.tags[-1]`. -/
def lastTagPath : JsonPathProfile.ReadPath := [key "user", key "tags", .fromEnd ⟨1, by decide⟩]
/-- `.n`, present `null`. -/
def nullPath : JsonPathProfile.ReadPath := [key "n"]
/-- `.missing`, absent. -/
def missingPath : JsonPathProfile.ReadPath := [key "missing"]
/-- `.dup`, a duplicate key. -/
def dupPath : JsonPathProfile.ReadPath := [key "dup"]

/-! ## 1. Order and repetitions follow the schedule -/

/-- `.user.name, .user.tags[-1], .user.name` -/
def stream : Prog := .comma (.read namePath) (.comma (.read lastTagPath) (.read namePath))
/-- `.user.name, .user.tags[-1]` -/
def forward : Prog := .comma (.read namePath) (.read lastTagPath)
/-- `.user.tags[-1], .user.name` -/
def backward : Prog := .comma (.read lastTagPath) (.read namePath)

example : stream.schedule = [namePath, lastTagPath, namePath] := rfl
example : stream.support.card = 2 := by
  simp [Prog.support, Prog.schedule, stream, namePath, lastTagPath, key]

theorem forward_support : forward.support = backward.support := by
  ext p; simp [Prog.support, Prog.schedule, forward, backward, or_comm]

example : stream.outputs (observe sampleDoc) = .ok [str "ada", str "z", str "ada"] := by cbv
theorem forward_outputs : forward.outputs (observe sampleDoc) = .ok [str "ada", str "z"] := by cbv
theorem backward_outputs : backward.outputs (observe sampleDoc) = .ok [str "z", str "ada"] := by
  cbv

/-- The same support, observed identically, yields different ordered outputs. -/
example : forward.support = backward.support ∧
    forward.outputs (observe sampleDoc) ≠ backward.outputs (observe sampleDoc) := by
  refine ⟨forward_support, ?_⟩
  rw [forward_outputs, backward_outputs]
  intro h
  injection h with h
  injection h with h
  have h' := congrArg (fun d : Doc => match d with
    | .scalar (some (.string us)) => us.length
    | _ => 0) h
  exact absurd h' (by decide)

/-- Outputs are determined by observations on the support: any other observation that
agrees there gives the same outputs. -/
example (ω : Observation) (h : ∀ p ∈ stream.support, ω p = observe sampleDoc p) :
    stream.outputs ω = .ok [str "ada", str "z", str "ada"] := by
  rw [outputs_congr_support h]; cbv

/-! ## 2. Agreement with `jq` -/

theorem stream_jq : Jq.eval .empty stream.toExpr sampleDoc =
    Jq.Outcome.ok [str "ada", str "z", str "ada"] :=
  eval_toExpr_of_outputs_ok sampleDoc_scalarUnicode (by cbv)

/-- `[.user.name, 7]` -/
def collected : Prog := .collect (.comma (.read namePath) (.lit (.number (.ofNat 7))))

theorem collected_jq : Jq.eval .empty collected.toExpr sampleDoc =
    Jq.Outcome.ok [arr [str "ada", num 7]] :=
  eval_toExpr_of_outputs_ok sampleDoc_scalarUnicode (by cbv)

/-- `{who: .user.name, last: .user.tags[-1], n: .n}`: one object correlating three reads of
the same document, with a present `null` kept as a value. -/
def projected : Prog := .project [("who", namePath), ("last", lastTagPath), ("n", nullPath)]

theorem projected_jq : Jq.eval .empty projected.toExpr sampleDoc =
    Jq.Outcome.ok [obj [("who", str "ada"), ("last", str "z"), ("n", null)]] :=
  eval_toExpr_of_outputs_ok sampleDoc_scalarUnicode (by cbv)

/-- The typed `getpath` model agrees on the end-relative read. -/
example : Jq.getPath sampleDoc (readPathToJqPath lastTagPath) = Jq.Outcome.pure (str "z") := by
  obtain ⟨v, hv, h⟩ := getPath_of_read_outputs sampleDoc_scalarUnicode
    (p := lastTagPath) (vs := [str "z"]) (by cbv)
  cases hv; exact h

-- The same filters written as `jq` source and run on the bytes.
#guard match queryJqOnWireBytes ".user.name, .user.tags[-1], .user.name" sampleBytes with
  | .ok { outputs := xs, error? := none } => xs.map JsonWire.getString? == [some "ada", some "z", some "ada"]
  | _ => false

#guard match queryJqOnWireBytes "{who: .user.name, last: .user.tags[-1], n: .n}" sampleBytes,
    jqOnWireBytes projected sampleBytes with
  | .ok a, .ok b =>
    a.outputs.length == b.outputs.length && (a.outputs.zip b.outputs).all (fun xy => Jq.eqVal xy.1 xy.2) &&
      a.error?.isNone && b.error?.isNone
  | _, _ => false

/-! ## 3. Present `null`, miss and invalid lookup -/

example : (Prog.read nullPath).outputs (observe sampleDoc) = .ok [null] := by cbv
example : (Prog.read missingPath).outputs (observe sampleDoc) = .error (.miss missingPath) := by
  cbv
example : (Prog.read dupPath).outputs (observe sampleDoc) =
    .error (.invalid dupPath (.duplicateKey "dup")) := by cbv

/-- A failure names the first failing read in schedule order. -/
example : (Prog.comma (.read namePath) (.comma (.read missingPath) (.read dupPath))).outputs
    (observe sampleDoc) = .error (.miss missingPath) := by cbv

-- `jq` answers `null` for both the present `null` and the miss, and the last duplicate:
-- outside the success region the observations carry information `jq` discards.
#guard match jqOnWireBytes (.comma (.read nullPath) (.read missingPath)) sampleBytes with
  | .ok { outputs := [.scalar none, .scalar none], error? := none } => true
  | _ => false

#guard match jqOnWireBytes (.read dupPath) sampleBytes with
  | .ok { outputs := [.scalar (some (.number d))], error? := none } => d == ⟨false, 2, 0⟩
  | _ => false

/-! ## 4. The square under decoding -/

example : (liftFormat wireFormat).query sampleBytes stream =
    some (.ok [str "ada", str "z", str "ada"]) := by
  rw [wireFormat_query_of_parse parse_sampleBytes]; cbv

example : jqOnWireBytes stream sampleBytes = .ok (Jq.Outcome.ok [str "ada", str "z", str "ada"]) :=
  jqOnWireBytes_of_query_ok parse_sampleBytes sampleDoc_scalarUnicode
    (by rw [wireFormat_query_of_parse parse_sampleBytes]; cbv)

example : jqOnWireBytes projected (JsonWire.encode sampleDoc) =
    .ok (Jq.Outcome.ok [obj [("who", str "ada"), ("last", str "z"), ("n", null)]]) := by
  rw [jqOnWireBytes_encode, projected_jq]

/-- JSON text, decoded by UTF-8 encoding it first. -/
abbrev textFormat : JsonFormat JsonPathProfile.ReadPath Obs :=
  wireFormat.comap (fun s : String => (⟨s.toUTF8⟩ : Bytes))

def textToWire : textFormat ⟶ wireFormat := wireFormat.comapHom _

example : (liftFormat textFormat).query sampleText projected =
    (liftFormat wireFormat).query sampleBytes projected :=
  liftFormat_query_onBytes textToWire sampleText projected

def badBytes : Bytes := ⟨"{\"user\":".toUTF8⟩

example : (liftFormat wireFormat).query badBytes stream = none := by cbv
example : ∃ e, jqOnWireBytes stream badBytes = .error e :=
  (wireFormat_query_eq_none_iff badBytes stream).1 (by cbv)

/-! ## 5. Along a path-observation morphism -/

/-- Path observations of `Json.Tree.Rfc`, through the lossless conversion to wire ASTs. -/
abbrev treeVariant : JsonVariant JsonPathProfile.ReadPath Obs :=
  ⟨Json.Tree.Rfc, fun t p => JsonPathProfile.resolve (treeToWireAst t) p⟩

def wireToTree : pathVariant ⟶ treeVariant :=
  ⟨wireAstToTree, fun a p => by
    change JsonPathProfile.resolve (treeToWireAst (wireAstToTree a)) p = _
    rw [treeToWireAst_wireAstToTree]⟩

example : projected.outputs (treeVariant.denote (wireAstToTree sampleDoc)) =
    .ok [obj [("who", str "ada"), ("last", str "z"), ("n", null)]] := by
  exact (liftVariant_outputs_onAst wireToTree sampleDoc projected).trans (by cbv)

/-- The same morphism, lifted to programs by the functor. -/
example : (liftVariantFunctor.map wireToTree).onAst sampleDoc = wireAstToTree sampleDoc := rfl

/-- Bytes decoded to trees: the lifted format morphism carries outputs across. -/
example (b : Bytes) (P : Prog) :
    (liftFormat (wireFormat.map wireToTree)).query b P = (liftFormat wireFormat).query b P :=
  liftFormat_query_onBytes (wireFormat.mapHom wireToTree) b P

end Silmaril.Formats.JsonQuery.JqPathSupport.Examples
