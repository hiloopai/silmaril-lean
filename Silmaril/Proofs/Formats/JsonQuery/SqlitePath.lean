module

public import Silmaril.Formats.JsonQuery.SqlitePath.Defs
public import Silmaril.Formats.JsonQuery.Thms
public import Silmaril.Formats.Sqlite.JsonPath.Thms
public import Silmaril.Formats.JsonWire.Encoding.Thms

/-!
# Proofs for `Silmaril.Formats.JsonQuery.SqlitePath`

Proves:
1. Four-way correspondence (`Sqlite.JsonPath` ↔ `JsonWire.Path` ↔ RFC 6901 ↔ `jq`)
   on ordinary key/index paths over scalar-Unicode `JsonWire.Ast`.
2. Correspondence between `JsonPathProfile.SQLite.lowerRead` + `JsonPathProfile.resolve`
   and `Sqlite.JsonPath.resolveBy` (including end-relative `[#-d]` steps), plus
   joint agreement with `jq` on `readPathToJqExpr`.
3. Encode/decode/query correspondence on RFC 8259 bytes via `JsonWire.parse_encode`,
   and commutation with `wireAstToTree`.
-/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonQuery.SqlitePath

open Silmaril.Formats
open Silmaril.Formats.JsonQuery
open Silmaril.Formats.JsonQuery.SqlitePath

/-! ## 1. Helper: unique filter match implies `find?` finds the same entry -/

private theorem find?_eq_some_of_filter_singleton {α : Type} (p : α → Bool)
    (xs : List α) (x : α) (h : xs.filter p = [x]) :
    xs.find? p = some x := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    simp only [List.filter_cons, List.find?_cons] at h ⊢
    cases hp : p y
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h
    · simp only [hp, ↓reduceIte, List.cons.injEq] at h
      exact congrArg some h.1

/-! ## 2. `JsonWire.Path.Reaches` implies `Sqlite.JsonPath` agrees -/

private theorem queryStep_of_stepReaches {N : Type}
    {root child : JsonWire.Ast N} {step : JsonStep}
    (h : JsonWire.Path.StepReaches root step child) :
    Sqlite.JsonPath.resolveStepBy JsonWire.stringUnits root
      (Sqlite.JsonPath.Step.ofJsonStep step) = some child := by
  cases h with
  | index hget =>
    simpa [Sqlite.JsonPath.Step.ofJsonStep, Sqlite.JsonPath.resolveStepBy] using hget
  | key hfilt =>
    rename_i entries name units
    simp only [Sqlite.JsonPath.Step.ofJsonStep, Sqlite.JsonPath.resolveStepBy]
    have hfind := find?_eq_some_of_filter_singleton
      (fun e : JsonWire.Units × JsonWire.Ast N => e.1 == JsonWire.stringUnits name)
      entries.toEntries (units, child) hfilt
    simp [hfind]

theorem queryOnWireAst_of_wirePath_reaches {N : Type}
    {root target : JsonWire.Ast N} {path : JsonPath}
    (h : JsonWire.Path.Reaches root path target) :
    queryOnWireAst root (Sqlite.JsonPath.Path.ofJsonPath path) = some target := by
  induction h with
  | nil _ => rfl
  | cons edge _ ih =>
    rename_i r0 child t0 step rest
    unfold queryOnWireAst
    simp only [Sqlite.JsonPath.Path.ofJsonPath, List.map_cons, Sqlite.JsonPath.resolveBy]
    rw [queryStep_of_stepReaches edge]
    exact ih

/-- Four-way agreement on scalar-Unicode `JsonWire.Ast`: whenever `JsonWire.Path.Reaches`
selects `target`, SQLite `JsonPath`, `JsonWire.Path`, RFC 6901 `JsonPointer`, and `jq`
all select `target`. -/
theorem four_way_of_wirePath_reaches
    {root target : JsonWire.Ast JsonWire.Decimal} {path : JsonPath}
    (hsc : AllKeysScalarUnicode root)
    (hreach : JsonWire.Path.Reaches root path target)
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryOnWireAst root (Sqlite.JsonPath.Path.ofJsonPath path) = some target ∧
    JsonWire.Path.resolve root path = .ok (some target) ∧
    JsonPointer.resolve root (jsonPathToPointer path) = .ok target ∧
    Jq.eval env (jsonPathToJqExpr path) root = Jq.Outcome.pure target := by
  obtain ⟨hwire, hptr, hjq⟩ := three_way_of_wirePath_reaches hsc hreach env
  exact ⟨queryOnWireAst_of_wirePath_reaches hreach, hwire, hptr, hjq⟩

/-! ## 3. `JsonPathProfile.SQLite.lowerRead` + `resolve` → `Sqlite.JsonPath` + `jq` -/

private theorem queryStep_ofProfileStep_of_lowerStep {N : Type}
    {root child : JsonWire.Ast N}
    {pstep : JsonPathProfile.SQLite.Step} {rstep : JsonPathProfile.ReadStep}
    (hlow : JsonPathProfile.SQLite.lowerStep pstep = .ok rstep)
    (hres : JsonPathProfile.resolveStep root rstep = .ok (some child)) :
    Sqlite.JsonPath.resolveStepBy JsonWire.stringUnits root (ofProfileStep pstep) = some child := by
  cases pstep with
  | bareLabel name =>
    simp only [JsonPathProfile.SQLite.lowerStep] at hlow
    split at hlow
    · simp only [JsonPathProfile.SQLite.lowerLabel] at hlow
      split at hlow
      · cases hlow
      · cases hlow
        have hstep : JsonWire.Path.resolveStep root (.key name) = .ok (some child) := hres
        have h1 : JsonWire.Path.resolve root [.key name] = .ok (some child) := by
          simp [JsonWire.Path.resolve, RawJsonPath.resolveBy,
            show RawJsonPath.resolveStepBy JsonWire.stringUnits
              JsonWire.Path.LookupError.duplicateKey root (.key name) = .ok (some child) from hstep]
        have hre := JsonWire.Path.resolve_eq_ok_some_iff.mp h1
        cases hre with
        | cons edge tail =>
          cases tail
          simpa [ofProfileStep, Sqlite.JsonPath.Step.ofJsonStep, Sqlite.JsonPath.resolveStepBy] using
            queryStep_of_stepReaches edge
    · cases hlow
  | quotedLabel name =>
    simp only [JsonPathProfile.SQLite.lowerStep, JsonPathProfile.SQLite.lowerLabel] at hlow
    split at hlow
    · cases hlow
    · cases hlow
      have hstep : JsonWire.Path.resolveStep root (.key name) = .ok (some child) := hres
      have h1 : JsonWire.Path.resolve root [.key name] = .ok (some child) := by
        simp [JsonWire.Path.resolve, RawJsonPath.resolveBy,
          show RawJsonPath.resolveStepBy JsonWire.stringUnits
            JsonWire.Path.LookupError.duplicateKey root (.key name) = .ok (some child) from hstep]
      have hre := JsonWire.Path.resolve_eq_ok_some_iff.mp h1
      cases hre with
      | cons edge tail =>
        cases tail
        simpa [ofProfileStep, Sqlite.JsonPath.Step.ofJsonStep, Sqlite.JsonPath.resolveStepBy] using
          queryStep_of_stepReaches edge
  | index i =>
    simp only [JsonPathProfile.SQLite.lowerStep] at hlow
    cases hlow
    have hstep : JsonWire.Path.resolveStep root (.index i) = .ok (some child) := hres
    have h1 : JsonWire.Path.resolve root [.index i] = .ok (some child) := by
      simp [JsonWire.Path.resolve, RawJsonPath.resolveBy,
        show RawJsonPath.resolveStepBy JsonWire.stringUnits
          JsonWire.Path.LookupError.duplicateKey root (.index i) = .ok (some child) from hstep]
    have hre := JsonWire.Path.resolve_eq_ok_some_iff.mp h1
    cases hre with
    | cons edge tail =>
      cases tail
      simpa [ofProfileStep, Sqlite.JsonPath.Step.ofJsonStep] using queryStep_of_stepReaches edge
  | fromEnd d =>
    cases d with
    | zero => simp [JsonPathProfile.SQLite.lowerStep] at hlow
    | succ n =>
      simp only [JsonPathProfile.SQLite.lowerStep] at hlow
      cases hlow
      cases root with
      | scalar _ => simp [JsonPathProfile.resolveStep] at hres
      | map _ => simp [JsonPathProfile.resolveStep] at hres
      | list elems =>
        simp only [JsonPathProfile.resolveStep] at hres
        split at hres
        · rename_i hle
          simp only [ofProfileStep, Sqlite.JsonPath.resolveStepBy, hle, ↓reduceIte]
          exact Except.ok.inj hres
        · simp at hres
  | append =>
    simp [JsonPathProfile.SQLite.lowerStep] at hlow

theorem queryOnWireAst_ofProfilePath_of_profile_resolve_some {N : Type}
    {root target : JsonWire.Ast N}
    {p : JsonPathProfile.SQLite.Path} {rpath : JsonPathProfile.ReadPath}
    (hlow : JsonPathProfile.SQLite.lowerRead p = .ok rpath)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target)) :
    queryOnWireAst root (ofProfilePath p) = some target := by
  induction p generalizing root rpath with
  | nil =>
    simp [JsonPathProfile.SQLite.lowerRead, pure, Except.pure] at hlow
    subst hlow
    simp [JsonPathProfile.resolve] at hres
    subst hres
    rfl
  | cons pstep prest ih =>
    simp only [JsonPathProfile.SQLite.lowerRead, List.mapM_cons, bind, Except.bind] at hlow
    cases h1 : JsonPathProfile.SQLite.lowerStep pstep with
    | error e => simp [h1] at hlow
    | ok rstep =>
      simp only [h1] at hlow
      cases h2 : prest.mapM JsonPathProfile.SQLite.lowerStep with
      | error e => simp [h2] at hlow
      | ok rrest =>
        simp only [h2, pure, Except.pure, Except.ok.injEq] at hlow
        subst hlow
        simp only [JsonPathProfile.resolve] at hres
        cases hs : JsonPathProfile.resolveStep root rstep with
        | error e => simp [hs] at hres
        | ok opt =>
          cases opt with
          | none => simp [hs] at hres
          | some child =>
            simp only [hs] at hres
            unfold queryOnWireAst
            simp only [ofProfilePath, List.map_cons, Sqlite.JsonPath.resolveBy]
            rw [queryStep_ofProfileStep_of_lowerStep h1 hs]
            exact ih h2 hres

theorem sqlitePath_and_jq_of_profile_resolve_some
    {root target : JsonWire.Ast JsonWire.Decimal}
    {p : JsonPathProfile.SQLite.Path} {rpath : JsonPathProfile.ReadPath}
    (hsc : AllKeysScalarUnicode root)
    (hlow : JsonPathProfile.SQLite.lowerRead p = .ok rpath)
    (hres : JsonPathProfile.resolve root rpath = .ok (some target))
    (env : Jq.Env (JsonWire.Ast JsonWire.Decimal)) :
    queryOnWireAst root (ofProfilePath p) = some target ∧
    Jq.eval env (readPathToJqExpr rpath) root = Jq.Outcome.pure target :=
  ⟨queryOnWireAst_ofProfilePath_of_profile_resolve_some hlow hres,
   jq_eval_of_readPath_resolve_some hsc hres env⟩

/-! ## 4. Encode / decode / query correspondence & `wireAstToTree` commutation -/

theorem queryOnWireBytes_encode (a : JsonWire.Ast JsonWire.Decimal)
    (path : Sqlite.JsonPath.Path) :
    queryOnWireBytes (JsonWire.encode a) path = .ok (queryOnWireAst a path) := by
  simp [queryOnWireBytes, parseWireBytes_encode, bind, Except.bind]

theorem queryOnRfcTree_wireAstToTree (a : JsonWire.Ast JsonWire.Decimal)
    (path : Sqlite.JsonPath.Path) :
    queryOnRfcTree (wireAstToTree a) path = (queryOnWireAst a path).map wireAstToTree := by
  simp [queryOnRfcTree, treeToWireAst_wireAstToTree]

end Silmaril.Proofs.Formats.JsonQuery.SqlitePath
