module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Defs
public import Silmaril.Formats.Dasl.BasicIr.Thms
public import Silmaril.X86.BufferLeaf.IR.Thms

public section

namespace Silmaril.Proofs.Elf.Corpus.SqliteDaslBag

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.X86

/-! ### 1. Abstract-name well-formedness & IR decode proofs (zero SHA-256 / BLAKE3) -/

theorem threadsafeObj_wf {Name : Type} : (threadsafeObj (Name := Name)).WF := by
  dsimp only [FunctionObj.WF, threadsafeObj, ImplBody.WF, ImplBody.bytes?,
    threadsafeIrEnv, DialectSpec.encodeEnvelope, scalarExprDialect, IrEnvelope.WF, ClaimRef.WF]
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩, ?_, by decide⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only
  exact ⟨by decide, by decide⟩

theorem get4Obj_wf {Name : Type} : (get4Obj (Name := Name)).WF := by
  dsimp only [FunctionObj.WF, get4Obj, ImplBody.WF, ImplBody.bytes?,
    get4IrEnv, DialectSpec.encodeEnvelope, scalarExprDialect, IrEnvelope.WF, ClaimRef.WF]
  refine ⟨by decide +kernel, ⟨by decide +kernel, by decide +kernel⟩,
    ⟨by decide +kernel, ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩, ?_, by decide⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only
  exact ⟨by decide, by decide⟩

theorem ogLeafPairBag_wf {Name : Type} (get4Name tsName : Name) :
    (ogLeafPairBag get4Name tsName).WF := by
  dsimp only [BagManifest.WF, ogLeafPairBag, BagManifest.memberIds, get4Obj, threadsafeObj]
  simp only [List.map_cons, List.map_nil]
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide, ?_, ?_, ?_, by decide⟩
  · intro entry hentry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl <;> (dsimp only; decide +kernel)
  · show (["sqlite3Get4byte", "sqlite3_threadsafe"]).IsChain (· < ·)
    refine .cons_cons ?_ (.singleton _)
    rw [String.lt_iff_toList_lt]
    exact List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.cons
      (List.Lex.cons (List.Lex.cons (List.Lex.cons (List.Lex.rel (by decide))))))))
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
    · exact ⟨by decide, by decide, by decide +kernel, _,
        List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    cases hr

theorem threadsafeIr_strict_ok {Name : Type} :
    decodeIr .strict (threadsafeIrEnv (Name := Name)) = .ok (.scalarExpr threadsafeExpr) := rfl

theorem get4Ir_strict_ok {Name : Type} :
    decodeIr .strict (get4IrEnv (Name := Name)) = .ok (.scalarExpr get4Expr) := rfl

theorem validJulianDayObj_wf {Name : Type} : (validJulianDayObj (Name := Name)).WF := by
  dsimp only [FunctionObj.WF, validJulianDayObj, ImplBody.WF, ImplBody.bytes?,
    validJulianDayIrEnv, DialectSpec.encodeEnvelope, scalarCfgDialect, IrEnvelope.WF, ClaimRef.WF]
  refine ⟨by decide +kernel, trivial,
    ⟨by decide +kernel, ⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩, ?_, by decide⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only
  exact ⟨by decide, by decide⟩

theorem computeYMDObj_wf {Name : Type} : (computeYMDObj (Name := Name)).WF := by
  dsimp only [FunctionObj.WF, computeYMDObj, ImplBody.WF, ImplBody.bytes?,
    computeYMDIrEnv, DialectSpec.encodeEnvelope, opaqueDialect, IrEnvelope.WF, ClaimRef.WF]
  refine ⟨by decide +kernel, trivial,
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, rfl⟩, ?_, by decide⟩
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  subst hc
  dsimp only
  exact ⟨by decide, by decide⟩

theorem julianDayCallBag_wf {Name : Type} (vjName cyName : Name) :
    (julianDayCallBag vjName cyName).WF := by
  dsimp only [BagManifest.WF, julianDayCallBag, BagManifest.memberIds, validJulianDayObj,
    computeYMDObj]
  simp only [List.map_cons, List.map_nil]
  refine ⟨by decide, trivial, by decide, ?_, by decide, by decide, by decide, ?_, by decide, ?_, ?_, by decide⟩
  · intro entry hentry
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hentry
    rcases hentry with rfl | rfl <;> (dsimp only; decide +kernel)
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact ⟨by decide, by decide, by decide +kernel⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    subst he
    exact ⟨by decide, by decide, by decide +kernel, _, List.mem_cons_self, rfl, rfl⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    subst hr
    dsimp only
    decide

theorem validJulianDayIr_strict_ok {Name : Type} :
    decodeIr .strict (validJulianDayIrEnv (Name := Name)) = .ok (.scalarCfg validJulianDayCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] validJulianDayCfg := by decide +kernel
  have hdec := BasicIr.dialect_roundtrip (Name := Name) scalarCfgDialect ⟨[.i64], [.i32]⟩
    [acyclicExt] validJulianDayCfg []
    (by dsimp [scalarCfgDialect]; decide)
    (by dsimp [scalarCfgDialect]; decide)
    (by decide) (by decide)
    (by dsimp [scalarCfgDialect]; decide)
    (by decide) hwf
  have henv : (validJulianDayIrEnv (Name := Name)).WF := by
    dsimp only [validJulianDayIrEnv, DialectSpec.encodeEnvelope, scalarCfgDialect, IrEnvelope.WF]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : (validJulianDayIrEnv (Name := Name)).dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

theorem validJulianDayIr_allowOpaque_ok {Name : Type} :
    decodeIr .allowOpaque (validJulianDayIrEnv (Name := Name)) = .ok (.scalarCfg validJulianDayCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] validJulianDayCfg := by decide +kernel
  have hdec := BasicIr.dialect_roundtrip (Name := Name) scalarCfgDialect ⟨[.i64], [.i32]⟩
    [acyclicExt] validJulianDayCfg []
    (by dsimp [scalarCfgDialect]; decide)
    (by dsimp [scalarCfgDialect]; decide)
    (by decide) (by decide)
    (by dsimp [scalarCfgDialect]; decide)
    (by decide) hwf
  have henv : (validJulianDayIrEnv (Name := Name)).WF := by
    dsimp only [validJulianDayIrEnv, DialectSpec.encodeEnvelope, scalarCfgDialect, IrEnvelope.WF]
    exact ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : (validJulianDayIrEnv (Name := Name)).dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

theorem computeYMDIr_allowOpaque_ok {Name : Type} :
    decodeIr .allowOpaque (computeYMDIrEnv (Name := Name)) = .ok (.opaque computeYMDOpaque) := rfl

theorem computeYMDIr_strict_rejected {Name : Type} :
    decodeIr .strict (computeYMDIrEnv (Name := Name)) = .error .opaqueRejected := rfl

/-! ### 2. Abstract-name resolution lemmas for arbitrary `CasStore Name` -/

theorem ogLeafPairBag_resolves_strict {Name : Type} {store : CasStore Name}
    {rootName get4Name tsName : Name}
    (hroot : store.readObj rootName = .found (ogLeafPairBag get4Name tsName).toDasl)
    (hg4 : store.readObj get4Name = .found (get4Obj (Name := Name)).toDasl)
    (hts : store.readObj tsName = .found (threadsafeObj (Name := Name)).toDasl) :
    ∃ rb, resolveBagRoot (some .strict) store rootName = .ok ⟨ogLeafPairBag get4Name tsName, rb⟩ ∧
      rb.lookup get4Id = some get4Obj ∧ rb.lookup threadsafeId = some threadsafeObj := by
  have hm1 : resolveMember (some .strict) store
      ⟨get4Id, (get4Obj (Name := Name)).funcType, get4Name⟩ = .ok get4Obj := by
    unfold resolveMember
    have hwf : (get4Obj (Name := Name)).check = true := (functionObj_check_iff _).mpr get4Obj_wf
    have hid : (get4Obj (Name := Name)).id = get4Id := rfl
    have henv : (get4Obj (Name := Name)).impl.envelope? = some get4IrEnv := rfl
    simp [hg4, functionObj_dasl_roundtrip, hwf, hid, henv, get4Ir_strict_ok]
  have hm2 : resolveMember (some .strict) store
      ⟨threadsafeId, (threadsafeObj (Name := Name)).funcType, tsName⟩ = .ok threadsafeObj := by
    unfold resolveMember
    have hwf : (threadsafeObj (Name := Name)).check = true :=
      (functionObj_check_iff _).mpr threadsafeObj_wf
    have hid : (threadsafeObj (Name := Name)).id = threadsafeId := rfl
    have henv : (threadsafeObj (Name := Name)).impl.envelope? = some threadsafeIrEnv := rfl
    simp [hts, functionObj_dasl_roundtrip, hwf, hid, henv, threadsafeIr_strict_ok]
  have hres : resolveMembers (some .strict) store (ogLeafPairBag get4Name tsName).members =
      .ok [(⟨get4Id, (get4Obj (Name := Name)).funcType, get4Name⟩, get4Obj),
           (⟨threadsafeId, (threadsafeObj (Name := Name)).funcType, tsName⟩, threadsafeObj)] := by
    simp [ogLeafPairBag, resolveMembers, hm1, hm2]
  have hbag := resolveBag_eq_ok_of_members (ogLeafPairBag_wf get4Name tsName) hres rfl
  refine ⟨⟨ogLeafPairBag_wf get4Name tsName, _, resolveMembers_map_fst hres⟩,
    resolveBagRoot_eq_ok hroot hbag, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (get4Id == threadsafeId) = false := by decide
    simp [ResolvedBag.lookup, hne]

theorem julianDayCallBag_resolves_allowOpaque {Name : Type} {store : CasStore Name}
    {rootName vjName cyName : Name}
    (hroot : store.readObj rootName = .found (julianDayCallBag vjName cyName).toDasl)
    (hvj : store.readObj vjName = .found (validJulianDayObj (Name := Name)).toDasl)
    (hcy : store.readObj cyName = .found (computeYMDObj (Name := Name)).toDasl) :
    ∃ rb, resolveBagRoot (some .allowOpaque) store rootName =
        .ok ⟨julianDayCallBag vjName cyName, rb⟩ ∧
      rb.lookup validJulianDayId = some validJulianDayObj ∧
      rb.lookup computeYMDId = some computeYMDObj := by
  have hm1 : resolveMember (some .allowOpaque) store
      ⟨validJulianDayId, (validJulianDayObj (Name := Name)).funcType, vjName⟩ =
      .ok validJulianDayObj := by
    unfold resolveMember
    have hwf : (validJulianDayObj (Name := Name)).check = true :=
      (functionObj_check_iff _).mpr validJulianDayObj_wf
    have hid : (validJulianDayObj (Name := Name)).id = validJulianDayId := rfl
    have henv : (validJulianDayObj (Name := Name)).impl.envelope? = some validJulianDayIrEnv := rfl
    simp [hvj, functionObj_dasl_roundtrip, hwf, hid, henv, validJulianDayIr_allowOpaque_ok]
  have hm2 : resolveMember (some .allowOpaque) store
      ⟨computeYMDId, (computeYMDObj (Name := Name)).funcType, cyName⟩ = .ok computeYMDObj := by
    unfold resolveMember
    have hwf : (computeYMDObj (Name := Name)).check = true :=
      (functionObj_check_iff _).mpr computeYMDObj_wf
    have hid : (computeYMDObj (Name := Name)).id = computeYMDId := rfl
    have henv : (computeYMDObj (Name := Name)).impl.envelope? = some computeYMDIrEnv := rfl
    simp [hcy, functionObj_dasl_roundtrip, hwf, hid, henv, computeYMDIr_allowOpaque_ok]
  have hres : resolveMembers (some .allowOpaque) store (julianDayCallBag vjName cyName).members =
      .ok [(⟨validJulianDayId, (validJulianDayObj (Name := Name)).funcType, vjName⟩,
              validJulianDayObj),
           (⟨computeYMDId, (computeYMDObj (Name := Name)).funcType, cyName⟩, computeYMDObj)] := by
    simp [julianDayCallBag, resolveMembers, hm1, hm2]
  have hblobs : resolveResiduals store (julianDayCallBag vjName cyName).residual = .ok () := rfl
  have hbag := resolveBag_eq_ok_of_members (julianDayCallBag_wf vjName cyName) hres hblobs
  refine ⟨⟨julianDayCallBag_wf vjName cyName, _, resolveMembers_map_fst hres⟩,
    resolveBagRoot_eq_ok hroot hbag, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (validJulianDayId == computeYMDId) = false := by decide
    simp [ResolvedBag.lookup, hne]

theorem julianDayCallBag_rejected_strict {Name : Type} {store : CasStore Name}
    {rootName vjName cyName : Name}
    (hroot : store.readObj rootName = .found (julianDayCallBag vjName cyName).toDasl)
    (hvj : store.readObj vjName = .found (validJulianDayObj (Name := Name)).toDasl)
    (hcy : store.readObj cyName = .found (computeYMDObj (Name := Name)).toDasl) :
    resolveBagRoot (some .strict) store rootName =
      .error (.irValidationFailed computeYMDId .opaqueRejected) := by
  have hm1 : resolveMember (some .strict) store
      ⟨validJulianDayId, (validJulianDayObj (Name := Name)).funcType, vjName⟩ =
      .ok validJulianDayObj := by
    unfold resolveMember
    have hwf : (validJulianDayObj (Name := Name)).check = true :=
      (functionObj_check_iff _).mpr validJulianDayObj_wf
    have hid : (validJulianDayObj (Name := Name)).id = validJulianDayId := rfl
    have henv : (validJulianDayObj (Name := Name)).impl.envelope? = some validJulianDayIrEnv := rfl
    simp [hvj, functionObj_dasl_roundtrip, hwf, hid, henv, validJulianDayIr_strict_ok]
  have hm2 : resolveMember (some .strict) store
      ⟨computeYMDId, (computeYMDObj (Name := Name)).funcType, cyName⟩ =
      .error (.irValidationFailed computeYMDId .opaqueRejected) := by
    unfold resolveMember
    have hwf : (computeYMDObj (Name := Name)).check = true :=
      (functionObj_check_iff _).mpr computeYMDObj_wf
    have hid : (computeYMDObj (Name := Name)).id = computeYMDId := rfl
    have henv : (computeYMDObj (Name := Name)).impl.envelope? = some computeYMDIrEnv := rfl
    simp [hcy, functionObj_dasl_roundtrip, hwf, hid, henv, computeYMDIr_strict_rejected]
  have hbag : resolveBag (some .strict) store (julianDayCallBag vjName cyName) =
      .error (.irValidationFailed computeYMDId .opaqueRejected) :=
    resolveBag_eq_error_of_members (julianDayCallBag_wf vjName cyName)
      (by simp [julianDayCallBag, resolveMembers, hm1, hm2])
  unfold resolveBagRoot
  rw [hroot]
  dsimp only
  rw [bagManifest_dasl_roundtrip]
  dsimp only
  rw [hbag]

/-! ### 3. Semantic proof bridges to existing SQLite leaf and bag theorems -/

theorem threadsafe_bytes_match_translationRecord {Name : Type} :
    (threadsafeObj (Name := Name)).impl.bytes? =
      some ⟨SqliteTranslationRecord.threadsafeDecl.sourceBytes.toArray⟩ := by
  dsimp only [threadsafeObj, ImplBody.bytes?]
  decide +kernel

theorem get4_bytes_match_translationRecord {Name : Type} :
    (get4Obj (Name := Name)).impl.bytes? =
      some ⟨SqliteTranslationRecord.getDecl.sourceBytes.toArray⟩ := by
  dsimp only [get4Obj, ImplBody.bytes?]
  decide +kernel

theorem threadsafe_ir_projects_to_pureLeaf :
    scalarExprToPureLeaf? threadsafeExpr = some (.literal 1#32) ∧
      ∀ xs, (PureLeaf.Canonical.Expr.literal 1#32).eval xs = 1#32 :=
  ⟨rfl, fun _ => rfl⟩

theorem get4_ir_projects_to_bufferLeaf :
    scalarExprToBufferIR? get4Expr = some (BufferLeaf.IR.recipe .get4) ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4 :=
  ⟨rfl, BufferLeaf.IR.recipe_sound .get4⟩

/-- Universal semantic bridge for the 3-block `scalar-cfg/v1` SSA CFG of
`validJulianDay`: for EVERY 64-bit input `x : BitVec 64`, evaluating the DASL
CFG returns `SqliteJulianDay.result x` (truncated to `i32`). -/
theorem validJulianDayCfg_eval_eq_result (x : BitVec 64) :
    validJulianDayCfg.evalPure 4 [.v64 x] =
      some (some (.v32 ((SqliteJulianDay.result x).setWidth 32))) := by
  have hiff : (x ≤ (0x1a6401072fdff : UInt64).toBitVec) ↔
      Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = true := by
    rw [Silmaril.Formats.Sqlite.DateTime.validIJD, decide_eq_true_eq,
      Silmaril.Formats.Sqlite.DateTime.maxIJD, BitVec.le_def, BitVec.toInt_eq_msb_cond]
    have hlt : x.toNat < 2 ^ 64 := x.isLt
    change x.toNat ≤ 464269060799999 ↔
      0 ≤ (if x.msb = true then (x.toNat : Int) - ↑(2 ^ 64) else (x.toNat : Int)) ∧
      (if x.msb = true then (x.toNat : Int) - ↑(2 ^ 64) else (x.toNat : Int)) ≤ 464269060799999
    cases hmsb : x.msb with
    | false =>
      have hhalf : x.toNat < 2 ^ 63 := by
        rw [BitVec.msb_eq_decide] at hmsb
        simp only [decide_eq_false_iff_not, not_le] at hmsb
        exact hmsb
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    | true =>
      have hhalf : 2 ^ 63 ≤ x.toNat := by
        rw [BitVec.msb_eq_decide] at hmsb
        exact of_decide_eq_true hmsb
      simp only [↓reduceIte]
      omega
  have hstep : validJulianDayCfg.evalPure 4 [.v64 x] =
      if decide (x ≤ (0x1a6401072fdff : UInt64).toBitVec) = true then
        some (some (ScalarVal.v32 (1 : UInt32).toBitVec))
      else
        some (some (ScalarVal.v32 (0 : UInt32).toBitVec)) := by
    unfold ScalarCfg.evalPure ScalarCfg.evalPureFrom
    simp only [validJulianDayCfg, findBlock, bindBlockArgs, lookupVal, List.find?,
      List.length_cons, List.length_nil, beq_self_eq_true]
    rfl
  rw [hstep]
  unfold SqliteJulianDay.result
  by_cases h : x ≤ (0x1a6401072fdff : UInt64).toBitVec
  · have hv : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = true := hiff.mp h
    simp only [decide_eq_true h, ↓reduceIte, hv]
    rfl
  · have hv : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt = false := by
      cases hval : Silmaril.Formats.Sqlite.DateTime.validIJD x.toInt with
      | false => rfl
      | true => exact absurd (hiff.mpr hval) h
    simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, hv]
    rfl

theorem julianDayBag_shape_matches_flattened {Name : Type} (vjName cyName : Name) (slot : Nat)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let flat := (SqliteJulianDay.Bag.Call.link slot tailEffects).flatten
    (julianDayCallBag vjName cyName).toShape.members.Perm flat.members ∧
    (julianDayCallBag vjName cyName).toShape.wires = flat.wires ∧
    (julianDayCallBag vjName cyName).toShape.imports.map (·.cut.name) = flat.imports.map (·.cut.name) ∧
    (julianDayCallBag vjName cyName).toShape.exports.map (·.cut.name) = flat.exports.map (·.cut.name) := by
  refine ⟨?_, rfl, rfl, ?_⟩
  · change [SqliteJulianDay.Bag.leaf, SqliteJulianDay.Bag.Call.caller].Perm
      [SqliteJulianDay.Bag.Call.caller, SqliteJulianDay.Bag.leaf]
    exact List.Perm.swap _ _ _
  · simp [julianDayCallBag, BagManifest.toShape, SqliteJulianDay.Bag.Call.link,
      Silmaril.Semantics.FunctionBag.LinkWitness.flatten,
      Silmaril.Semantics.FunctionBag.LinkWitness.remaining,
      Silmaril.Semantics.FunctionBag.LinkWitness.resolve,
      SqliteJulianDay.Bag.Call.siblings, Silmaril.Semantics.FunctionBag.Shape.append,
      SqliteJulianDay.Bag.Call.binding, SqliteJulianDay.Bag.Call.callImport,
      SqliteJulianDay.Bag.Call.errorTail, SqliteJulianDay.Bag.Call.leafIngress,
      SqliteJulianDay.Bag.leafShape, SqliteJulianDay.Bag.leafExport,
      SqliteJulianDay.Bag.Call.caller, SqliteJulianDay.Bag.leaf,
      SqliteJulianDay.Bag.Call.callSite]

end Silmaril.Proofs.Elf.Corpus.SqliteDaslBag
