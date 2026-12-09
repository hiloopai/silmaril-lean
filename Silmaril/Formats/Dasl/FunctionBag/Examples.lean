module

public import Silmaril.Formats.Dasl.AsmFuncType.Thms
public import Silmaril.Formats.Dasl.BasicIr.Thms
public import Silmaril.Formats.Dasl.CallGraph.Defs
public import Silmaril.Formats.Dasl.FunctionBag.Thms
public import Silmaril.Formats.Dasl.FunctionBag.Wire.Thms

/-! # Kernel-checked positive and negative tests for abstract-name DASL bags, IR, and BDASL boundary

Exercises:
1. Abstract-name (`Name := Nat`) `AsmFuncType`, `BasicIr`, and `FunctionBag`
   round-trips, dialect extensibility, mutually recursive bags with acyclic
   object links, and fail-closed schema/interface/dangling/foreign checks —
   with zero CID or digest assumptions.
2. Typed BDASL wire boundary (`Name := Wire.BdaslCid`, `casOfBdasl`) showing
   canonical DRISL round-trip, raw (`0x55`) vs object (`0x71`) codec
   disjointness, malformed CBOR rejection, and rejection of BLAKE3 (`0x1e`)
   CIDs by the SHA-256-only DASL profile.
-/

@[expose] public section

namespace Silmaril.Formats.Dasl.FunctionBag.Examples

open Silmaril.Formats.Cbor
open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Wire

/-! ### 1. Positive & negative `AsmFuncType` checks -/

theorem sysvVoidToI32Pure_wf : (sysvVoidToI32Pure).WF := by decide +kernel
theorem sysvPtrToI32ReadOnly_wf : (sysvPtrToI32ReadOnly).WF := by decide +kernel
theorem sysvI64ToI32Pure_wf : (sysvI64ToI32Pure).WF := by decide +kernel
theorem sysvPtrToVoidReadWrite_wf : (sysvPtrToVoidReadWrite).WF := by decide +kernel

def checkedVoidI32 : CheckedFuncType := ⟨sysvVoidToI32Pure, sysvVoidToI32Pure_wf⟩

theorem checkedVoidI32_bdasl_wire_roundtrip :
    let tree : Shallow Dasl.Wire.BdaslCid := AsmFuncType.toDasl checkedVoidI32
    Dasl.Wire.Profile.bdasl.render? tree = some (bdaslBytes tree) ∧
      (Dasl.Wire.Profile.bdasl.parse? (bdaslBytes tree)).bind AsmFuncType.fromDasl? =
        some checkedVoidI32 := by
  have hsmall : smallNoDictB (AsmFuncType.toDasl (Ref := Link Dasl.Wire.BdaslCid) (Name := Empty)
      checkedVoidI32) = true := by decide +kernel
  have hlinks : allBdaslLinksSupportedB (AsmFuncType.toDasl (Ref := Link Dasl.Wire.BdaslCid)
      (Name := Empty) checkedVoidI32) = true := by decide +kernel
  obtain ⟨hr, hp⟩ := bdasl_roundtrip_pair _ hsmall hlinks
  refine ⟨hr, ?_⟩
  rw [hp]
  exact AsmFuncType.dasl_roundtrip checkedVoidI32

def badOverlapType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [.rax], preserved := [.rax, .rbx] } }

theorem badOverlapType_rejected : badOverlapType.check = false := by decide +kernel

def badReturnPreservedType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [], preserved := [.rax, .rbx] } }

theorem badReturnPreservedType_rejected : badReturnPreservedType.check = false := by decide +kernel

def badArityType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [] } }

theorem badArityType_rejected : badArityType.check = false := by decide +kernel

def badWidthType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [.reg .rdi 32] } }

theorem badWidthType_rejected : badWidthType.check = false := by decide +kernel

def badRspParamType : FuncType :=
  { sysvPtrToI32ReadOnly with abi := { sysvPtrToI32ReadOnly.abi with paramLocs := [.reg .rsp 64] } }

theorem badRspParamType_rejected : badRspParamType.check = false := by decide +kernel

def badUnsortedRegsType : FuncType :=
  { sysvVoidToI32Pure with
    abi := { sysvVoidToI32Pure.abi with clobbered := [.rcx, .rax], preserved := [.rbx] } }

theorem badUnsortedRegsType_rejected : badUnsortedRegsType.check = false := by decide +kernel

def badDupAnnType : FuncType :=
  sysvVoidToI32Pure [⟨"note", "a"⟩, ⟨"note", "b"⟩]

theorem badDupAnnType_rejected : badDupAnnType.check = false := by
  rw [FuncType.check, decide_eq_false_iff_not]
  intro h
  have hc := h.2.2.2.2.2.2.2.2.2.2.2
  simp [badDupAnnType, sysvVoidToI32Pure] at hc

theorem asmFuncType_unknown_version_rejected :
    AsmFuncType.fromDasl?
      (Encode.list.encode [.string "silmaril/asm-func-type/v99",
        AsmFuncType.Shape.body.encode sysvVoidToI32Pure] : Shallow Nat) = none := by
  decide +kernel

theorem asmFuncType_unknown_conv_rejected :
    AsmFuncType.Shape.callingConv.decode? (.string "win64" : Shallow Nat) = none := rfl

/-! ### 2. Positive & negative `BasicIr` checks over abstract `Name := Nat` -/

def constOneExpr : ScalarExpr := .constI32 1
def constOneEnv {Name : Type} : IrEnvelope Name :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [pureNoMemExt] constOneExpr

theorem constOneEnv_strict_ok {Name : Type} :
    decodeIr .strict (constOneEnv (Name := Name)) = .ok (.scalarExpr constOneExpr) := rfl

def loadSwapExpr : ScalarExpr := .bswap32 (.loadLE32 (.param 0))
def loadSwapEnv {Name : Type} : IrEnvelope Name :=
  scalarExprDialect.encodeEnvelope ⟨[.ptr], [.i32]⟩ [] loadSwapExpr

theorem loadSwapEnv_strict_ok {Name : Type} :
    decodeIr .strict (loadSwapEnv (Name := Name)) = .ok (.scalarExpr loadSwapExpr) := rfl

def loadSwapBadPureEnv : IrEnvelope Nat :=
  scalarExprDialect.encodeEnvelope ⟨[.ptr], [.i32]⟩ [pureNoMemExt] loadSwapExpr

theorem loadSwap_rejected_under_pureNoMem :
    decodeIr .strict loadSwapBadPureEnv = .error .payloadInvalid := rfl

def unknownCriticalEnv : IrEnvelope Nat :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ ["simd-avx512/v1"] constOneExpr

theorem unknown_critical_ext_rejected :
    decodeIr .strict unknownCriticalEnv = .error (.unsupportedCriticalExt "simd-avx512/v1") := rfl

def unknownDialectEnv : IrEnvelope Nat :=
  ⟨"vendor/llvm-ir/v1", 1, ⟨[], [.i32]⟩, [], .string "ret i32 1", []⟩

theorem unknown_dialect_rejected :
    decodeIr .strict unknownDialectEnv = .error (.unknownDialect "vendor/llvm-ir/v1") := rfl

theorem unknown_scalar_op_rejected :
    ScalarExpr.decode? (Encode.list.encode [.string "udiv", .string "w32", .i64 1, .i64 2] :
      Shallow Nat) = none := rfl

def badParamExprEnv : IrEnvelope Nat :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [] (.param 0)

def badTypeAddEnv : IrEnvelope Nat :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [] (.add .w32 (.constI64 1) (.constI32 2))

theorem bad_param_expr_rejected :
    decodeIr .strict badParamExprEnv = .error .payloadInvalid := rfl

theorem bad_type_add_rejected :
    decodeIr .strict badTypeAddEnv = .error .payloadInvalid := rfl

def diamondCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩],
       [⟨1, .i64, .constI64 10⟩, ⟨2, .bool, .ule .w64 0 1⟩],
       .condBr 2 1 [] 2 []⟩,
     ⟨1, [], [⟨3, .i32, .constI32 1⟩], .ret (some 3)⟩,
     ⟨2, [], [⟨4, .i32, .constI32 0⟩], .ret (some 4)⟩]

def diamondCfgEnv {Name : Type} : IrEnvelope Name :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [acyclicExt] diamondCfg

theorem diamondCfg_strict_ok :
    decodeIr .strict (diamondCfgEnv (Name := Nat)) = .ok (.scalarCfg diamondCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] diamondCfg := by decide +kernel
  have hdec := dialect_roundtrip (Name := Nat) scalarCfgDialect ⟨[.i64], [.i32]⟩ [acyclicExt]
    diamondCfg [] (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : (diamondCfgEnv (Name := Nat)).WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : (diamondCfgEnv (Name := Nat)).dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

def loopCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩], [], .br 1 [0]⟩,
     ⟨1, [⟨1, .i64⟩], [], .br 0 [1]⟩]

def loopCfgAcyclicEnv : IrEnvelope Nat :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [acyclicExt] loopCfg

def loopCfgGeneralEnv : IrEnvelope Nat :=
  scalarCfgDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ [] loopCfg

theorem loopCfg_rejected_under_acyclic :
    decodeIr .strict loopCfgAcyclicEnv = .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[.i64], [.i32]⟩ [acyclicExt] loopCfg := by decide +kernel
  have henv : loopCfgAcyclicEnv.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : loopCfgAcyclicEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [loopCfgAcyclicEnv, DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

theorem loopCfg_accepted_without_acyclic :
    decodeIr .strict loopCfgGeneralEnv = .ok (.scalarCfg loopCfg) := by
  have hwf : ScalarCfg.WF ⟨[.i64], [.i32]⟩ [] loopCfg := by decide +kernel
  have hdec := dialect_roundtrip (Name := Nat) scalarCfgDialect ⟨[.i64], [.i32]⟩ [] loopCfg []
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hwf
  have henv : loopCfgGeneralEnv.WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : loopCfgGeneralEnv.dialect = scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  exact congrArg (Except.map DecodedIr.scalarCfg) hdec

def undefVarCfg : ScalarCfg where
  blocks := [⟨0, [], [⟨1, .i32, .add .w32 99 99⟩], .ret (some 1)⟩]

theorem undefVarCfg_rejected :
    decodeIr .strict ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg) =
      .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[], [.i32]⟩ [] undefVarCfg := by decide +kernel
  have henv : ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg).WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[], [.i32]⟩ [] undefVarCfg).dialect =
      scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

def badBranchArgCfg : ScalarCfg where
  blocks :=
    [⟨0, [⟨0, .i64⟩], [], .br 1 [0]⟩,
     ⟨1, [⟨1, .i32⟩], [], .ret (some 1)⟩]

theorem badBranchArgCfg_rejected :
    decodeIr .strict ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg) =
      .error .payloadInvalid := by
  have hnotwf : ¬ ScalarCfg.WF ⟨[.i64], [.i32]⟩ [] badBranchArgCfg := by decide +kernel
  have henv : ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg).WF :=
    ⟨by decide, by decide, by decide, by decide, by decide⟩
  unfold decodeIr
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hd : ((scalarCfgDialect (Name := Nat)).encodeEnvelope ⟨[.i64], [.i32]⟩ [] badBranchArgCfg).dialect =
      scalarCfgDialectTag := rfl
  have hne : scalarCfgDialectTag ≠ scalarExprDialectTag := by decide
  simp only [hd, hne, ↓reduceIte]
  unfold DialectSpec.decodeEnvelope
  simp only [henv, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp [DialectSpec.encodeEnvelope, scalarCfgDialect, firstUnsupportedExt,
    CfgShape.scalarCfg.recovers, hnotwf, Except.map]

def sampleOpaque : OpaqueBody := ⟨"untranslated switch dispatch", "x86-64/raw"⟩
def sampleOpaqueEnv {Name : Type} : IrEnvelope Name :=
  opaqueDialect.encodeEnvelope ⟨[.ptr], []⟩ [] sampleOpaque

theorem opaque_rejected_strict {Name : Type} :
    decodeIr .strict (sampleOpaqueEnv (Name := Name)) = .error .opaqueRejected := rfl

theorem opaque_accepted_allowOpaque {Name : Type} :
    decodeIr .allowOpaque (sampleOpaqueEnv (Name := Name)) = .ok (.opaque sampleOpaque) := rfl

/-- Extensibility proof: a third external dialect plugs into `IrEnvelope Name`
without altering `IrEnvelope` or its codec. -/
def toyConstDialect {Name : Type} : DialectSpec Name UInt64 where
  tag := "example/ir/const-tag/v1"
  profileVersion := 1
  supportedCritical := []
  codec := Encode.bits
  WF sig _ _ := sig.returns = [.i64]
  decWF := fun _ _ _ => inferInstance

def toyEnv : IrEnvelope Dasl.Wire.BdaslCid :=
  toyConstDialect.encodeEnvelope ⟨[], [.i64]⟩ [] 42

theorem toyDialect_bdasl_wire_roundtrip :
    (IrEnvelope.wireDecode? Dasl.Wire.Profile.bdasl
        (bdaslBytes (BasicIr.Shape.envelope.encode toyEnv))).bind
      (fun e => (toyConstDialect.decodeEnvelope e).toOption) = some 42 := by
  have hsmall : smallNoDictB (BasicIr.Shape.envelope.encode toyEnv) = true := by decide +kernel
  have hlinks : allBdaslLinksSupportedB (BasicIr.Shape.envelope.encode toyEnv) = true := by decide +kernel
  obtain ⟨_, hp⟩ := bdasl_roundtrip_pair _ hsmall hlinks
  have hdec : IrEnvelope.wireDecode? Dasl.Wire.Profile.bdasl
      (bdaslBytes (BasicIr.Shape.envelope.encode toyEnv)) = some toyEnv := by
    unfold IrEnvelope.wireDecode? Dasl.Wire.Profile.decode?
    rw [hp]
    exact BasicIr.envelope_dasl_roundtrip toyEnv
  rw [hdec]
  decide

/-! ### 3. Abstract-name (`Name := Nat`) mutually recursive bag & acyclic object links -/

def pingId : LogicalId := ⟨0, 1⟩
def pongId : LogicalId := ⟨0, 2⟩

def pingObj {Name : Type} : FunctionObj Name where
  id := pingId
  funcType := sysvVoidToI32Pure
  provenance := none
  impl := .paired .x86_64 ⟨#[0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3]⟩ false constOneEnv
  claims := []
  annotations := []

def pongObj {Name : Type} : FunctionObj Name where
  id := pongId
  funcType := sysvVoidToI32Pure
  provenance := none
  impl := .ir constOneEnv
  claims := []
  annotations := []

/-- Mutually recursive bag over abstract `Name`: `ping -> ping`, `ping -> pong`,
`pong -> ping` in logical `wires`, while object links point strictly downward. -/
def cyclicBag {Name : Type} (pingName pongName padBlobName : Name) : BagManifest Name where
  bagName := "mutual-recursion-example"
  provenance := none
  members :=
    [⟨pingId, sysvVoidToI32Pure, pingName⟩,
     ⟨pongId, sysvVoidToI32Pure, pongName⟩]
  wires :=
    [⟨pingId, 0x0, pingId, .call⟩,
     ⟨pingId, 0x5, pongId, .call⟩,
     ⟨pongId, 0x0, pingId, .tail⟩]
  imports := []
  exports := [⟨"ping", pingId, none, "ping", sysvVoidToI32Pure⟩]
  residual := [⟨0, "pad-0", some padBlobName, "alignment padding"⟩]
  annotations := []

def natCyclicBag : BagManifest Nat := cyclicBag 10 20 99

theorem natCyclicBag_wf : natCyclicBag.WF := by decide +kernel

theorem natCyclicBag_shape_valid : natCyclicBag.toShape.Valid :=
  bagManifest_wf_toShape_valid natCyclicBag_wf

def natCyclicStore : CasStore Nat :=
  CasStore.ofLists
    [(30, natCyclicBag.toDasl), (10, (pingObj (Name := Nat)).toDasl),
     (20, (pongObj (Name := Nat)).toDasl)]
    [(99, ⟨#[0x90, 0x90]⟩)]

theorem natCyclicBag_resolves_root :
    ∃ rb, resolveBagRoot (some .strict) natCyclicStore 30 = .ok ⟨natCyclicBag, rb⟩ ∧
      rb.lookup pingId = some pingObj ∧ rb.lookup pongId = some pongObj := by
  have h1 : resolveMember (some .strict) natCyclicStore ⟨pingId, sysvVoidToI32Pure, 10⟩ =
      .ok pingObj := by
    unfold resolveMember
    have hst : natCyclicStore.readObj 10 = .found (pingObj (Name := Nat)).toDasl := rfl
    have hwf : (pingObj (Name := Nat)).check = true := by decide
    have hid : (pingObj (Name := Nat)).id = pingId := rfl
    have hty : (pingObj (Name := Nat)).funcType = sysvVoidToI32Pure := rfl
    have henv : (pingObj (Name := Nat)).impl.envelope? = some constOneEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, constOneEnv_strict_ok]
  have h2 : resolveMember (some .strict) natCyclicStore ⟨pongId, sysvVoidToI32Pure, 20⟩ =
      .ok pongObj := by
    unfold resolveMember
    have hst : natCyclicStore.readObj 20 = .found (pongObj (Name := Nat)).toDasl := rfl
    have hwf : (pongObj (Name := Nat)).check = true := by decide
    have hid : (pongObj (Name := Nat)).id = pongId := rfl
    have hty : (pongObj (Name := Nat)).funcType = sysvVoidToI32Pure := rfl
    have henv : (pongObj (Name := Nat)).impl.envelope? = some constOneEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, constOneEnv_strict_ok]
  have hres : resolveMembers (some .strict) natCyclicStore natCyclicBag.members =
      .ok [(⟨pingId, sysvVoidToI32Pure, 10⟩, pingObj),
           (⟨pongId, sysvVoidToI32Pure, 20⟩, pongObj)] := by
    simp [natCyclicBag, cyclicBag, resolveMembers, h1, h2]
  have hblobs : resolveResiduals natCyclicStore natCyclicBag.residual = .ok () := rfl
  have hbag := resolveBag_eq_ok_of_members natCyclicBag_wf hres hblobs
  refine ⟨⟨natCyclicBag_wf, _, resolveMembers_map_fst hres⟩,
    resolveBagRoot_eq_ok rfl hbag, ?_, ?_⟩
  · simp [ResolvedBag.lookup]
  · have hne : (pingId == pongId) = false := by decide
    simp [ResolvedBag.lookup, hne]

theorem pingObj_no_obj_links (child : Nat) :
    Link.obj child ∉ (pingObj (Name := Nat)).toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Dasl.Wire.toOrdered (pingObj (Name := Nat)).toDasl) = [] := rfl
  simp [h]

theorem pongObj_no_obj_links (child : Nat) :
    Link.obj child ∉ (pongObj (Name := Nat)).toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Dasl.Wire.toOrdered (pongObj (Name := Nat)).toDasl) = [] := rfl
  simp [h]

theorem natCyclicBag_no_self_link :
    Link.obj (30 : Nat) ∉ natCyclicBag.toDasl.directLinks := by
  rw [mem_directLinks_iff_mem_drisl_links]
  have h : Drisl.links (Dasl.Wire.toOrdered natCyclicBag.toDasl) =
      [.obj 10, .obj 20, .blob 99] := rfl
  rw [h]
  decide

/-- The content-link graph over abstract `Nat` names is strictly acyclic despite
the mutual-recursion cycle and self-loop in `natCyclicBag.wires`. -/
theorem natCyclicBag_object_links_acyclic :
    ∀ c, ¬ _root_.Relation.TransGen
      (fun parent child => Depends natCyclicStore.toDaslStore child parent) c c := by
  apply depthOne_store_depends_acyclic (manifestName := (30 : Nat))
  · intro c tree hne hobj child
    unfold CasStore.toDaslStore natCyclicStore CasStore.ofLists at hobj
    dsimp only [List.find?] at hobj
    have hne30 : (30 == c) = false := beq_false_of_ne (Ne.symm hne)
    simp only [hne30] at hobj
    by_cases h10 : 10 = c
    · subst h10; simp at hobj; subst hobj; exact pingObj_no_obj_links child
    · have hne10 : (10 == c) = false := beq_false_of_ne h10
      simp only [hne10] at hobj
      by_cases h20 : 20 = c
      · subst h20; simp at hobj; subst hobj; exact pongObj_no_obj_links child
      · have hne20 : (20 == c) = false := beq_false_of_ne h20
        simp [hne20] at hobj
  · intro tree hobj
    have htree : tree = natCyclicBag.toDasl := by
      unfold CasStore.toDaslStore natCyclicStore CasStore.ofLists at hobj
      simp at hobj
      exact hobj.symm
    subst htree
    exact natCyclicBag_no_self_link

/-! ### 4. Abstract-CAS negative tests (missing root, dangling member/blob, foreign schema, mismatch) -/

theorem bag_unknown_version_rejected :
    BagManifest.fromDasl?
      (Encode.list.encode [.string "silmaril/function-bag/v99", .null] : Shallow Nat) = none := rfl

def emptyNatStore : CasStore Nat := CasStore.ofLists [] []

theorem missing_root_rejected :
    resolveBagRoot (some .strict) emptyNatStore 30 = .error (.missingRoot 30) := rfl

theorem dangling_member_rejected :
    resolveBag (some .strict) emptyNatStore natCyclicBag = .error (.danglingLink pingId 10) := by
  have h1 : resolveMember (some .strict) emptyNatStore ⟨pingId, sysvVoidToI32Pure, 10⟩ =
      .error (.danglingLink pingId 10) := rfl
  exact resolveBag_eq_error_of_members natCyclicBag_wf
    (by simp [natCyclicBag, cyclicBag, resolveMembers, h1])

/-- Missing residual raw blob fails closed with `.danglingBlobLink`. -/
def missingBlobStore : CasStore Nat :=
  CasStore.ofLists
    [(30, natCyclicBag.toDasl), (10, (pingObj (Name := Nat)).toDasl),
     (20, (pongObj (Name := Nat)).toDasl)]
    []

theorem dangling_blob_rejected :
    resolveBag (some .strict) missingBlobStore natCyclicBag =
      .error (.danglingBlobLink "pad-0" 99) := by
  have h1 : resolveMember (some .strict) missingBlobStore ⟨pingId, sysvVoidToI32Pure, 10⟩ =
      .ok pingObj := by
    unfold resolveMember
    have hst : missingBlobStore.readObj 10 = .found (pingObj (Name := Nat)).toDasl := rfl
    have hwf : (pingObj (Name := Nat)).check = true := by decide
    have hid : (pingObj (Name := Nat)).id = pingId := rfl
    have hty : (pingObj (Name := Nat)).funcType = sysvVoidToI32Pure := rfl
    have henv : (pingObj (Name := Nat)).impl.envelope? = some constOneEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, constOneEnv_strict_ok]
  have h2 : resolveMember (some .strict) missingBlobStore ⟨pongId, sysvVoidToI32Pure, 20⟩ =
      .ok pongObj := by
    unfold resolveMember
    have hst : missingBlobStore.readObj 20 = .found (pongObj (Name := Nat)).toDasl := rfl
    have hwf : (pongObj (Name := Nat)).check = true := by decide
    have hid : (pongObj (Name := Nat)).id = pongId := rfl
    have hty : (pongObj (Name := Nat)).funcType = sysvVoidToI32Pure := rfl
    have henv : (pongObj (Name := Nat)).impl.envelope? = some constOneEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, constOneEnv_strict_ok]
  have hres : resolveMembers (some .strict) missingBlobStore natCyclicBag.members =
      .ok [(⟨pingId, sysvVoidToI32Pure, 10⟩, pingObj),
           (⟨pongId, sysvVoidToI32Pure, 20⟩, pongObj)] := by
    simp [natCyclicBag, cyclicBag, resolveMembers, h1, h2]
  have hblobs : resolveResiduals missingBlobStore natCyclicBag.residual =
      .error (.danglingBlobLink "pad-0" 99) := rfl
  unfold resolveBag
  simp only [natCyclicBag_wf, ↓reduceDIte]
  split
  · rename_i herr; rw [hres] at herr; cases herr
  · rename_i ps hps; rw [hres] at hps; injection hps with heq; subst heq; rw [hblobs]

/-- Foreign DASL schema (`silmaril/call-graph/v1`) stored at root or member is rejected. -/
def foreignCallGraph : CallGraph.Graph where
  provenance := ⟨String.ofList (List.replicate 64 '0'), "m/v1", "s/v1"⟩
  nodes := []
  sites := []

theorem foreignCallGraph_wf : foreignCallGraph.WF := by decide +kernel

def foreignCallGraphTree {Name : Type} : Shallow Name :=
  CallGraph.toDasl ⟨foreignCallGraph, foreignCallGraph_wf⟩

def foreignRootStore : CasStore Nat := CasStore.ofLists [(30, foreignCallGraphTree)] []
def foreignMemberStore : CasStore Nat :=
  CasStore.ofLists [(10, foreignCallGraphTree), (20, (pongObj (Name := Nat)).toDasl)] []

theorem foreign_root_rejected :
    resolveBagRoot (some .strict) foreignRootStore 30 = .error (.foreignRootSchema 30) := rfl

theorem foreign_member_rejected :
    resolveBag (some .strict) foreignMemberStore natCyclicBag =
      .error (.foreignOrBadSchema pingId 10) := by
  have h1 : resolveMember (some .strict) foreignMemberStore ⟨pingId, sysvVoidToI32Pure, 10⟩ =
      .error (.foreignOrBadSchema pingId 10) := rfl
  exact resolveBag_eq_error_of_members natCyclicBag_wf
    (by simp [natCyclicBag, cyclicBag, resolveMembers, h1])

/-- Logical ID mismatch (same object reused across two different logical IDs). -/
def swappedMemberStore : CasStore Nat :=
  CasStore.ofLists [(10, (pongObj (Name := Nat)).toDasl), (20, (pongObj (Name := Nat)).toDasl)] []

theorem id_mismatch_rejected :
    resolveBag (some .strict) swappedMemberStore natCyclicBag =
      .error (.idMismatch pingId pongId 10) := by
  have hwf : (pongObj (Name := Nat)).check = true := by decide
  have hne : (pongObj (Name := Nat)).id ≠ pingId := by decide
  have h1 : resolveMember (some .strict) swappedMemberStore ⟨pingId, sysvVoidToI32Pure, 10⟩ =
      .error (.idMismatch pingId pongId 10) := by
    unfold resolveMember
    have hst : swappedMemberStore.readObj 10 = .found (pongObj (Name := Nat)).toDasl := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hne]
    rfl
  exact resolveBag_eq_error_of_members natCyclicBag_wf
    (by simp [natCyclicBag, cyclicBag, resolveMembers, h1])

/-- ABI/interface mismatch between manifest and resolved function object. -/
def wrongInterfaceBag : BagManifest Nat :=
  { natCyclicBag with
    members := [⟨pingId, sysvPtrToI32ReadOnly, 10⟩, ⟨pongId, sysvVoidToI32Pure, 20⟩]
    exports := [⟨"ping", pingId, none, "ping", sysvPtrToI32ReadOnly⟩] }

theorem wrongInterfaceBag_wf : wrongInterfaceBag.WF := by decide +kernel

theorem interface_mismatch_rejected :
    resolveBag (some .strict) natCyclicStore wrongInterfaceBag =
      .error (.interfaceMismatch pingId 10) := by
  have hwf : (pingObj (Name := Nat)).check = true := by decide
  have hid : (pingObj (Name := Nat)).id = pingId := rfl
  have htyNe : (pingObj (Name := Nat)).funcType ≠ sysvPtrToI32ReadOnly := by decide
  have h1 : resolveMember (some .strict) natCyclicStore ⟨pingId, sysvPtrToI32ReadOnly, 10⟩ =
      .error (.interfaceMismatch pingId 10) := by
    unfold resolveMember
    have hst : natCyclicStore.readObj 10 = .found (pingObj (Name := Nat)).toDasl := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, htyNe]
  exact resolveBag_eq_error_of_members wrongInterfaceBag_wf
    (by simp [wrongInterfaceBag, resolveMembers, h1])

/-- Opaque IR rejected under `.strict` and admitted under `.allowOpaque`. -/
def opaqueFnObj : FunctionObj Nat where
  id := pingId
  funcType := sysvPtrToVoidReadWrite
  provenance := none
  impl := .ir sampleOpaqueEnv
  claims := []
  annotations := []

def opaqueBag : BagManifest Nat where
  bagName := "opaque-ir-bag"
  provenance := none
  members := [⟨pingId, sysvPtrToVoidReadWrite, 10⟩]
  wires := []
  imports := []
  exports := []
  residual := []
  annotations := []

theorem opaqueBag_wf : opaqueBag.WF := by decide +kernel
def opaqueStore : CasStore Nat := CasStore.ofLists [(10, opaqueFnObj.toDasl)] []

theorem opaque_ir_rejected_in_strict_bag :
    resolveBag (some .strict) opaqueStore opaqueBag =
      .error (.irValidationFailed pingId .opaqueRejected) := by
  have hwf : opaqueFnObj.check = true := by decide
  have h1 : resolveMember (some .strict) opaqueStore ⟨pingId, sysvPtrToVoidReadWrite, 10⟩ =
      .error (.irValidationFailed pingId .opaqueRejected) := by
    unfold resolveMember
    have hst : opaqueStore.readObj 10 = .found opaqueFnObj.toDasl := rfl
    have hid : opaqueFnObj.id = pingId := rfl
    have hty : opaqueFnObj.funcType = sysvPtrToVoidReadWrite := rfl
    have henv : opaqueFnObj.impl.envelope? = some sampleOpaqueEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, opaque_rejected_strict]
  exact resolveBag_eq_error_of_members opaqueBag_wf (by simp [opaqueBag, resolveMembers, h1])

theorem opaque_ir_accepted_in_allowOpaque_bag :
    ∃ rb, resolveBag (some .allowOpaque) opaqueStore opaqueBag = .ok rb ∧
      rb.lookup pingId = some opaqueFnObj := by
  have hwf : opaqueFnObj.check = true := by decide
  have h1 : resolveMember (some .allowOpaque) opaqueStore ⟨pingId, sysvPtrToVoidReadWrite, 10⟩ =
      .ok opaqueFnObj := by
    unfold resolveMember
    have hst : opaqueStore.readObj 10 = .found opaqueFnObj.toDasl := rfl
    have hid : opaqueFnObj.id = pingId := rfl
    have hty : opaqueFnObj.funcType = sysvPtrToVoidReadWrite := rfl
    have henv : opaqueFnObj.impl.envelope? = some sampleOpaqueEnv := rfl
    simp [hst, functionObj_dasl_roundtrip, hwf, hid, hty, henv, opaque_accepted_allowOpaque]
  have hres : resolveMembers (some .allowOpaque) opaqueStore opaqueBag.members =
      .ok [(⟨pingId, sysvPtrToVoidReadWrite, 10⟩, opaqueFnObj)] := by
    simp [opaqueBag, resolveMembers, h1]
  exact ⟨⟨opaqueBag_wf, _, resolveMembers_map_fst hres⟩,
    resolveBag_eq_ok_of_members opaqueBag_wf hres rfl, by simp [ResolvedBag.lookup]⟩

/-- Invalid manifest shapes fail `BagManifest.WF`. -/
def dupMemberBag : BagManifest Nat :=
  { natCyclicBag with
    members := [⟨pingId, sysvVoidToI32Pure, 10⟩, ⟨pingId, sysvVoidToI32Pure, 10⟩] }

def missingWireTargetBag : BagManifest Nat :=
  { natCyclicBag with wires := [⟨pingId, 0, ⟨9, 9⟩, .call⟩] }

def badExportTypeBag : BagManifest Nat :=
  { natCyclicBag with exports := [⟨"ping", pingId, none, "ping", sysvPtrToI32ReadOnly⟩] }

theorem dupMemberBag_rejected :
    resolveBag none natCyclicStore dupMemberBag = .error .invalidManifest := by
  have hbad : ¬ dupMemberBag.WF := by decide +kernel
  simp [resolveBag, hbad]

theorem missingWireTargetBag_rejected :
    resolveBag none natCyclicStore missingWireTargetBag = .error .invalidManifest := by
  have hbad : ¬ missingWireTargetBag.WF := by decide +kernel
  simp [resolveBag, hbad]

theorem badExportTypeBag_rejected :
    resolveBag none natCyclicStore badExportTypeBag = .error .invalidManifest := by
  have hbad : ¬ badExportTypeBag.WF := by decide +kernel
  simp [resolveBag, hbad]

/-! ### 5. Typed BDASL wire boundary tests (BLAKE3-coded CIDs, raw/object confusion, bad CBOR) -/

def sampleBdaslObjCid (b : UInt8) : Dasl.Wire.BdaslCid :=
  mkBdaslBlake3ObjectCid (List.replicate 32 b) (by simp)

def sampleBdaslRawCid (b : UInt8) : Dasl.Wire.BdaslCid :=
  mkBdaslBlake3RawCid (List.replicate 32 b) (by simp)

/-- BLAKE3 (`0x1e`) CIDs are accepted by BDASL and rejected by the SHA-256-only DASL profile. -/
theorem blake3_cid_accepted_bdasl_rejected_dasl :
    Dasl.Wire.bdaslCidCodec.parse? (sampleBdaslObjCid 0x11).val = some (.obj (sampleBdaslObjCid 0x11)) ∧
    Dasl.Wire.bdaslCidCodec.parse? (sampleBdaslRawCid 0x22).val = some (.blob (sampleBdaslRawCid 0x22)) ∧
    Dasl.Wire.cidCodec.parse? (sampleBdaslObjCid 0x11).val = none := by
  decide +kernel

def bdaslCyclicBag : BagManifest Dasl.Wire.BdaslCid :=
  cyclicBag (sampleBdaslObjCid 0x11) (sampleBdaslObjCid 0x22) (sampleBdaslRawCid 0x99)

theorem bdaslCyclicBag_wire_roundtrip :
    Dasl.Wire.Profile.bdasl.parse? (bdaslBytes bdaslCyclicBag.toDasl) =
      some bdaslCyclicBag.toDasl := by
  have hsmall : smallNoDictB bdaslCyclicBag.toDasl = true := by decide +kernel
  have hlinks : allBdaslLinksSupportedB bdaslCyclicBag.toDasl = true := by decide +kernel
  exact (bdasl_roundtrip_pair _ hsmall hlinks).2

/-- Raw-as-object confusion at BDASL boundary: a raw `0x55` CID requested as an
object root or member yields `.invalidRootWire` / `.invalidMemberWire`. -/
def rawAsObjBdaslStore : CasStore Dasl.Wire.BdaslCid :=
  casOfBdasl (readerOfList [(sampleBdaslRawCid 0x44, bdaslBytes bdaslCyclicBag.toDasl)])

theorem bdasl_raw_cid_as_root_rejected :
    resolveBagRoot (some .strict) rawAsObjBdaslStore (sampleBdaslRawCid 0x44) =
      .error (.invalidRootWire (sampleBdaslRawCid 0x44)) := by
  have hraw : bdaslBlobName (sampleBdaslRawCid 0x44) = true := rfl
  have hinv := casOfBdasl_readObj_raw_invalid (readerOfList [(sampleBdaslRawCid 0x44,
    bdaslBytes bdaslCyclicBag.toDasl)]) hraw
  unfold resolveBagRoot rawAsObjBdaslStore
  rw [hinv]

/-- Object-as-raw confusion at BDASL boundary: an object `0x71` CID referenced in
`residual.blobLink` yields `.invalidBlobWire`. -/
def objAsBlobBdaslStore : CasStore Dasl.Wire.BdaslCid :=
  casOfBdasl (readerOfList [(sampleBdaslObjCid 0x55, ⟨#[0x90]⟩)])

theorem bdasl_obj_cid_as_blob_rejected :
    resolveResiduals objAsBlobBdaslStore [⟨0, "bad-blob", some (sampleBdaslObjCid 0x55), "wrong codec"⟩] =
      .error (.invalidBlobWire "bad-blob" (sampleBdaslObjCid 0x55)) := by
  have hobj : Dasl.Wire.Profile.bdasl.objectName (sampleBdaslObjCid 0x55) = true := rfl
  have hinv := casOfBdasl_readBlob_obj_invalid (readerOfList [(sampleBdaslObjCid 0x55, ⟨#[0x90]⟩)]) hobj
  unfold resolveResiduals objAsBlobBdaslStore
  dsimp only
  rw [hinv]

/-- Malformed / non-canonical CBOR bytes (`0x9f 0xff` indefinite array) at BDASL
root fail with `.invalidRootWire`. -/
def malformedBdaslStore : CasStore Dasl.Wire.BdaslCid :=
  casOfBdasl (readerOfList [(sampleBdaslObjCid 0x66, ⟨#[0x9f, 0xff]⟩)])

theorem bdasl_malformed_cbor_root_rejected :
    resolveBagRoot (some .strict) malformedBdaslStore (sampleBdaslObjCid 0x66) =
      .error (.invalidRootWire (sampleBdaslObjCid 0x66)) := by
  have hbad : Dasl.Wire.Profile.bdasl.parse? ⟨#[0x9f, 0xff]⟩ = none := by decide +kernel
  have hobj : Dasl.Wire.Profile.bdasl.objectName (sampleBdaslObjCid 0x66) = true := rfl
  have hst : malformedBdaslStore.readObj (sampleBdaslObjCid 0x66) = .invalidWire := by
    unfold malformedBdaslStore casOfBdasl casOfWireProfile readerOfList
    simp [hobj, hbad]
  unfold resolveBagRoot
  rw [hst]

end Silmaril.Formats.Dasl.FunctionBag.Examples
