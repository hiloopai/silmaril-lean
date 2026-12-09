module

public import Silmaril.Formats.JsonQuery.JqPathSupport.Defs
public import Silmaril.Formats.JsonQuery.Thms
public import Silmaril.Formats.JsonQuery.Category.Thms
import Silmaril.Proofs.Formats.JsonQuery.JqPathSupport

/-!
# Theorems for `Silmaril.Formats.JsonQuery.JqPathSupport`

Longer proofs are in `Silmaril.Proofs.Formats.JsonQuery.JqPathSupport`.

1. **Observation extensionality and finite support.** A program's outputs depend only on the
   observations of the paths in its support (`outputs_congr_support`); they factor through an
   observation of the support alone (`outputs_eq_outputsOn`).
2. **Order and multiplicity.** For read streams (reads joined by commas) the outputs are the
   schedule's values in schedule order, repetitions included (`outputs_eq_readAll`).
3. **Well-formedness.** Outputs succeed exactly when every scheduled read reaches a value
   (`outputs_ok_iff`, `outputs_ok_iff_allReach`). A failure is the first failing read, and a
   miss (`.ok none`) is reported apart from an invalid lookup (`.error _`)
   (`outputs_error_miss`, `outputs_error_invalid`); a present `null` is a value.
4. **Agreement with `jq`.** On a document whose object keys are all scalar Unicode, successful
   outputs are exactly the outputs of `Jq.eval` on `Prog.toExpr`, with no runtime error
   (`eval_toExpr_of_outputs_ok`, `eval_toExpr_of_allReach`); a single read also agrees with
   typed `Jq.getPath` (`getPath_of_read_outputs`).
5. **Commuting squares.** Under decoding, the program outputs factor through the
   path-observation interpreter (`liftFormat_query`) and match byte-level `jq`
   (`jqOnWireBytes_of_query_ok`); decode failure is shared (`wireFormat_query_eq_none_iff`).
   Along `JsonQuery.Category`, path-observation morphisms preserve every program's outputs
   (`liftVariant_outputs_onAst`, `liftFormat_query_onBytes`) and lifting commutes with the
   forgetful functor (`liftFormatFunctor_comp_toVariant`).

Outside the success region no claim is made about `jq`: `jq` answers `null` on a missing key
and is last-wins on duplicate keys, while observations report `.miss` and `.invalid`.
-/

@[expose] public section

namespace Silmaril.Formats.JsonQuery.JqPathSupport

open CategoryTheory
open JsonPathProfile (ReadPath)

/-! ## Reading one observation -/

theorem readObs_eq_ok_iff {p : ReadPath} {o : Obs} {v : Doc} :
    readObs p o = .ok v ↔ o = .ok (some v) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.readObs_eq_ok_iff

theorem readObs_null (p : ReadPath) : readObs p (.ok (some (.scalar none))) = .ok (.scalar none) :=
  rfl

theorem readObs_miss (p : ReadPath) : readObs p (.ok none) = .error (.miss p) := rfl

theorem readObs_invalid (p : ReadPath) (e : JsonWire.Path.LookupError) :
    readObs p (.error e) = .error (.invalid p e) := rfl

/-! ## Observation extensionality and finite support -/

theorem mem_support_iff {P : Prog} {p : ReadPath} : p ∈ P.support ↔ p ∈ P.schedule :=
  List.mem_toFinset

theorem outputs_congr {P : Prog} {ω₁ ω₂ : Observation}
    (h : ∀ p ∈ P.schedule, ω₁ p = ω₂ p) : P.outputs ω₁ = P.outputs ω₂ :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_congr h

theorem outputs_congr_support {P : Prog} {ω₁ ω₂ : Observation}
    (h : ∀ p ∈ P.support, ω₁ p = ω₂ p) : P.outputs ω₁ = P.outputs ω₂ :=
  outputs_congr fun p hp => h p (mem_support_iff.2 hp)

theorem outputs_eq_outputsOn (P : Prog) (ω : Observation) :
    P.outputs ω = P.outputsOn (fun p => ω p.1) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_eq_outputsOn P ω

/-! ## Order and multiplicity -/

theorem readAll_append (ω : Observation) (ps qs : List ReadPath) :
    readAll ω (ps ++ qs) = (do
      let xs ← readAll ω ps
      let ys ← readAll ω qs
      pure (xs ++ ys)) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.readAll_append ω ps qs

/-- A read stream outputs its schedule's values, in order and with repetitions. -/
theorem outputs_eq_readAll {P : Prog} (hP : P.IsReadStream) (ω : Observation) :
    P.outputs ω = readAll ω P.schedule :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_eq_readAll_of_isReadStream ω hP

/-! ## Well-formedness: success is reach; failures are miss or invalid lookup -/

theorem outputs_ok_iff {P : Prog} {ω : Observation} :
    (∃ vs, P.outputs ω = .ok vs) ↔ ∀ p ∈ P.schedule, ∃ v, ω p = .ok (some v) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_ok_iff

theorem outputs_ok_iff_allReach {P : Prog} {doc : Doc} :
    (∃ vs, P.outputs (observe doc) = .ok vs) ↔ P.AllReach doc :=
  outputs_ok_iff

theorem outputs_error_miss {P : Prog} {ω : Observation} {q : ReadPath}
    (h : P.outputs ω = .error (.miss q)) : q ∈ P.schedule ∧ ω q = .ok none :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_error_miss h

theorem outputs_error_invalid {P : Prog} {ω : Observation} {q : ReadPath}
    {e : JsonWire.Path.LookupError} (h : P.outputs ω = .error (.invalid q e)) :
    q ∈ P.schedule ∧ ω q = .error e :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.outputs_error_invalid h

/-! ## Agreement with the modeled `jq` evaluator -/

/-- On scalar-Unicode documents, successful path-observation outputs are `jq`'s outputs. -/
theorem eval_toExpr_of_outputs_ok {doc : Doc} (hsc : AllKeysScalarUnicode doc) {P : Prog}
    {vs : List Doc} (h : P.outputs (observe doc) = .ok vs)
    (env : Jq.Env Doc := Jq.Env.empty) :
    Jq.eval env P.toExpr doc = Jq.Outcome.ok vs :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.eval_toExpr_of_outputs_ok hsc env h

theorem eval_toExpr_of_allReach {doc : Doc} (hsc : AllKeysScalarUnicode doc) {P : Prog}
    (hreach : P.AllReach doc) (env : Jq.Env Doc := Jq.Env.empty) :
    ∃ vs, P.outputs (observe doc) = .ok vs ∧ Jq.eval env P.toExpr doc = Jq.Outcome.ok vs :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.eval_toExpr_of_allReach hsc env hreach

/-- One typed path read agrees with `Jq.getPath` on `readPathToJqPath`. -/
theorem getPath_of_read_outputs {doc : Doc} (hsc : AllKeysScalarUnicode doc) {p : ReadPath}
    {vs : List Doc} (h : (Prog.read p).outputs (observe doc) = .ok vs) :
    ∃ v, vs = [v] ∧ Jq.getPath doc (readPathToJqPath p) = Jq.Outcome.pure v :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.getPath_of_read_outputs hsc h

/-! ## The square under decoding -/

/-- Program outputs on raw input factor through the format's path-observation interpreter. -/
theorem liftFormat_query {F : JsonFormat ReadPath Obs} (b : F.Bytes) (P : Prog) :
    (liftFormat F).query b P = (F.interpret b).map (Prog.outputs · P) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.liftFormat_query b P

theorem wireFormat_query_of_parse {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (P : Prog) : (liftFormat wireFormat).query b P = some (P.outputs (observe doc)) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.wireFormat_query_of_parse hdec P

theorem jqOnWireBytes_of_parse {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (P : Prog) (env : Jq.Env Doc := Jq.Env.empty) :
    jqOnWireBytes P b env = .ok (Jq.eval env P.toExpr doc) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.jqOnWireBytes_of_parse hdec P env

/-- The square: decode then observe paths and assemble, or decode then run `jq`. -/
theorem jqOnWireBytes_of_query_ok {b : Bytes} {doc : Doc} (hdec : parseWireBytes b = .ok doc)
    (hsc : AllKeysScalarUnicode doc) {P : Prog} {vs : List Doc}
    (hq : (liftFormat wireFormat).query b P = some (.ok vs))
    (env : Jq.Env Doc := Jq.Env.empty) :
    jqOnWireBytes P b env = .ok (Jq.Outcome.ok vs) :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.jqOnWireBytes_of_query_ok hdec hsc hq env

/-- Both sides of the square fail to decode on the same inputs. -/
theorem wireFormat_query_eq_none_iff (b : Bytes) (P : Prog)
    (env : Jq.Env Doc := Jq.Env.empty) :
    (liftFormat wireFormat).query b P = none ↔ ∃ e, jqOnWireBytes P b env = .error e :=
  Silmaril.Proofs.Formats.JsonQuery.JqPathSupport.wireFormat_query_eq_none_iff b P env

theorem wireFormat_query_encode (a : Doc) (P : Prog) :
    (liftFormat wireFormat).query (JsonWire.encode a) P = some (P.outputs (observe a)) :=
  wireFormat_query_of_parse (parseWireBytes_encode a) P

theorem jqOnWireBytes_encode (P : Prog) (a : Doc) (env : Jq.Env Doc := Jq.Env.empty) :
    jqOnWireBytes P (JsonWire.encode a) env = .ok (Jq.eval env P.toExpr a) :=
  jqOnWireBytes_of_parse (parseWireBytes_encode a) P env

/-! ## Squares along the categories -/

universe v w

/-- A path-observation morphism preserves the outputs of every program. -/
theorem liftVariant_outputs_onAst {X Y : JsonVariant.{0, 0, v} ReadPath Obs} (f : X ⟶ Y)
    (a : X.Ast) (P : Prog) : P.outputs (Y.denote (f.onAst a)) = P.outputs (X.denote a) :=
  (liftVariantHom f).denote_onAst a P

/-- A path-observation format morphism preserves every program's byte-level outputs. -/
theorem liftFormat_query_onBytes {F G : JsonFormat.{0, 0, v, w} ReadPath Obs} (f : F ⟶ G)
    (b : F.Bytes) (P : Prog) : (liftFormat G).query (f.onBytes b) P = (liftFormat F).query b P :=
  JsonFormat.Hom.query_onBytes (liftFormatHom f) b P

@[simp] theorem liftVariantFunctor_obj (X : JsonVariant.{0, 0, v} ReadPath Obs) :
    liftVariantFunctor.obj X = liftVariant X := rfl

@[simp] theorem liftVariantFunctor_map_onAst {X Y : JsonVariant.{0, 0, v} ReadPath Obs}
    (f : X ⟶ Y) (a : X.Ast) : (liftVariantFunctor.map f).onAst a = f.onAst a := rfl

@[simp] theorem liftFormatFunctor_obj (F : JsonFormat.{0, 0, v, w} ReadPath Obs) :
    liftFormatFunctor.obj F = liftFormat F := rfl

@[simp] theorem liftFormatFunctor_map_onBytes {F G : JsonFormat.{0, 0, v, w} ReadPath Obs}
    (f : F ⟶ G) (b : F.Bytes) : (liftFormatFunctor.map f).onBytes b = f.onBytes b := rfl

/-- Lifting commutes with forgetting bytes: the square of functors commutes on the nose. -/
theorem liftFormatFunctor_comp_toVariant :
    (liftFormatFunctor.{v, w} ⋙ JsonFormat.toVariant) =
      (JsonFormat.toVariant ⋙ liftVariantFunctor.{v}) :=
  rfl

end Silmaril.Formats.JsonQuery.JqPathSupport
