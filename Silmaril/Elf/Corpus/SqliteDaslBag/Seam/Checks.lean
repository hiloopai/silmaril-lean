module

public import Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Thms
public import Silmaril.Elf.Corpus.SqliteDaslBag.Thms
public import Silmaril.Elf.Corpus.SqliteDaslBag.BdaslFixture

/-! # Positive replays and fail-closed negative checks for the abstract-CAS & BDASL execution seam

Exercises:
1. Full end-to-end positive replays on BOTH abstract `Name := Nat` stores and
   the single-source-of-truth BDASL BLAKE3 fixture (`BdaslFixture.lean`) for
   pinned SQLite 3.54.1 `computeYMD -> validJulianDay` and the `-Og` leaf pair
   (`sqlite3_threadsafe` + `sqlite3Get4byte`).
2. Fail-closed negative checks: wrong body bytes (with forged `ClaimRef`), wrong
   ABI/binding, opaque body smuggling, unexpected relocations, mismatched IR,
   unresolved `datetimeError` import dropped or closed as a wire, cross-bag
   mismatch, missing root, missing member, raw-as-object BDASL CID confusion,
   and malformed CBOR at BDASL root.
-/

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks

open Silmaril.Formats.Dasl
open Silmaril.Formats.Dasl.AsmFuncType
open Silmaril.Formats.Dasl.BasicIr
open Silmaril.Formats.Dasl.FunctionBag
open Silmaril.Formats.Dasl.FunctionBag.Wire
open Silmaril.Elf.Corpus
open Silmaril.Elf.Corpus.SqliteDaslBag
open Silmaril.Elf.Corpus.SqliteDaslBag.Seam
open Silmaril.Elf.Corpus.SqliteDaslBag.BdaslFixture
open Silmaril.Elf.Link
open Silmaril.Machine.Execution (Reaches)
open Silmaril.Process (Memory)
open Silmaril.Process.CLI
open Silmaril.Semantics.FunctionBag
open Silmaril.X86
open Silmaril.X86.Link (Blob)

/-! ### Reusable positive replay builders polymorphic in `Name` -/

theorem julianDay_cut_root_replay {Name : Type} {store : CasStore Name}
    {rootName vjName cyName : Name}
    (hroot : store.readObj rootName = .found (julianDayCallBag vjName cyName).toDasl)
    (hvj : store.readObj vjName = .found (validJulianDayObj (Name := Name)).toDasl)
    (hcy : store.readObj cyName = .found (computeYMDObj (Name := Name)).toDasl) :
    ∃ witness, checkJulianDayCutRoot store rootName = .ok witness ∧
      witness.manifest = julianDayCallBag vjName cyName ∧
      witness.calleeCfg = validJulianDayCfg := by
  obtain ⟨rb, hdr, hrbLookV, hrbLookC⟩ := julianDayCallBag_resolves_allowOpaque hroot hvj hcy
  have hcal : checkStrictPairedMember validJulianDaySpec rb =
      .ok ⟨⟨validJulianDayId, (validJulianDayObj (Name := Name)).funcType, vjName⟩,
        validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩ :=
    checkStrictPairedMember_eq_ok rfl hrbLookV rfl rfl validJulianDayIr_strict_ok
  have hclr : checkOpaqueCaller computeYMDId (computeYMDObj (Name := Unit)).funcType rb =
      .ok ⟨⟨computeYMDId, (computeYMDObj (Name := Name)).funcType, cyName⟩,
        computeYMDObj, computeYMDOpaque⟩ :=
    checkOpaqueCaller_eq_ok rfl hrbLookC rfl rfl computeYMDIr_allowOpaque_ok
  have hwires : (julianDayCallBag vjName cyName).wires = [expectedJulianDayWire] := rfl
  have himp : checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b
      (some datetimeErrorId) "datetimeError" sysvPtrToVoidReadWrite .tail
      (julianDayCallBag vjName cyName) =
      .ok ⟨"computeYMD+0x12b:datetimeError", computeYMDId, 0x12b, some datetimeErrorId,
        "datetimeError", sysvPtrToVoidReadWrite, .tail⟩ := rfl
  have hexp : checkAmbientExport "validJulianDay" validJulianDayId "validJulianDay"
      (validJulianDayObj (Name := Unit)).funcType (julianDayCallBag vjName cyName) =
      .ok ⟨"validJulianDay", validJulianDayId, none, "validJulianDay",
        (validJulianDayObj (Name := Unit)).funcType⟩ := rfl
  refine ⟨⟨julianDayCallBag vjName cyName, rb,
    ⟨⟨validJulianDayId, (validJulianDayObj (Name := Name)).funcType, vjName⟩,
      validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩,
    validJulianDayCfg,
    ⟨⟨computeYMDId, (computeYMDObj (Name := Name)).funcType, cyName⟩,
      computeYMDObj, computeYMDOpaque⟩,
    ⟨"computeYMD+0x12b:datetimeError", computeYMDId, 0x12b, some datetimeErrorId,
      "datetimeError", sysvPtrToVoidReadWrite, .tail⟩,
    ⟨"validJulianDay", validJulianDayId, none, "validJulianDay",
      (validJulianDayObj (Name := Unit)).funcType⟩⟩,
    ?_, rfl, rfl⟩
  rw [checkJulianDayCutRoot_eq_of_ok hdr]
  unfold checkJulianDayCutBag
  rw [hcal, hclr, hwires]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [himp, hexp]

theorem ogLeafPair_root_replay {Name : Type} {store : CasStore Name}
    {rootName g4Name tsName : Name}
    (hroot : store.readObj rootName = .found (ogLeafPairBag g4Name tsName).toDasl)
    (hg4 : store.readObj g4Name = .found (get4Obj (Name := Name)).toDasl)
    (hts : store.readObj tsName = .found (threadsafeObj (Name := Name)).toDasl) :
    ∃ witness, checkOgLeafPairRoot store rootName = .ok witness ∧
      witness.manifest = ogLeafPairBag g4Name tsName ∧
      witness.threadsafePureLeaf = .literal 1#32 ∧
      witness.get4BufferIr = BufferLeaf.IR.recipe .get4 := by
  obtain ⟨rb, hdr, hlookG4, hlookTS⟩ := ogLeafPairBag_resolves_strict hroot hg4 hts
  have htsChk : checkStrictPairedMember threadsafeSpec rb =
      .ok ⟨⟨threadsafeId, (threadsafeObj (Name := Name)).funcType, tsName⟩,
        threadsafeObj, threadsafeIrEnv, .scalarExpr threadsafeExpr⟩ :=
    checkStrictPairedMember_eq_ok rfl hlookTS rfl rfl threadsafeIr_strict_ok
  have hg4Chk : checkStrictPairedMember get4Spec rb =
      .ok ⟨⟨get4Id, (get4Obj (Name := Name)).funcType, g4Name⟩,
        get4Obj, get4IrEnv, .scalarExpr get4Expr⟩ :=
    checkStrictPairedMember_eq_ok rfl hlookG4 rfl rfl get4Ir_strict_ok
  have hwires : (ogLeafPairBag g4Name tsName).wires.isEmpty = true := rfl
  have htsExp : checkAmbientExport "sqlite3_threadsafe" threadsafeId "sqlite3_threadsafe"
      (threadsafeObj (Name := Unit)).funcType (ogLeafPairBag g4Name tsName) =
      .ok ⟨"sqlite3_threadsafe", threadsafeId, none, "sqlite3_threadsafe",
        (threadsafeObj (Name := Unit)).funcType⟩ := rfl
  have hg4Exp : checkAmbientExport "sqlite3Get4byte" get4Id "sqlite3Get4byte"
      (get4Obj (Name := Unit)).funcType (ogLeafPairBag g4Name tsName) =
      .ok ⟨"sqlite3Get4byte", get4Id, none, "sqlite3Get4byte",
        (get4Obj (Name := Unit)).funcType⟩ := rfl
  refine ⟨⟨ogLeafPairBag g4Name tsName, rb,
    ⟨⟨threadsafeId, (threadsafeObj (Name := Name)).funcType, tsName⟩,
      threadsafeObj, threadsafeIrEnv, .scalarExpr threadsafeExpr⟩,
    .literal 1#32,
    ⟨⟨get4Id, (get4Obj (Name := Name)).funcType, g4Name⟩,
      get4Obj, get4IrEnv, .scalarExpr get4Expr⟩,
    BufferLeaf.IR.recipe .get4,
    ⟨"sqlite3_threadsafe", threadsafeId, none, "sqlite3_threadsafe",
      (threadsafeObj (Name := Unit)).funcType⟩,
    ⟨"sqlite3Get4byte", get4Id, none, "sqlite3Get4byte",
      (get4Obj (Name := Unit)).funcType⟩⟩,
    ?_, rfl, rfl, rfl⟩
  rw [checkOgLeafPairRoot_eq_of_ok hdr]
  unfold checkOgLeafPairBag
  rw [htsChk, hg4Chk, hwires]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [htsExp, hg4Exp]
  simp only [threadsafe_ir_projects_to_pureLeaf.1, get4_ir_projects_to_bufferLeaf.1]

/-! ### 1. Positive replays over abstract `Name := Nat` (zero CID / digest machinery) -/

def natJulianBag : BagManifest Nat := julianDayCallBag 101 102
def natJulianStore : CasStore Nat :=
  CasStore.ofLists
    [(100, natJulianBag.toDasl), (101, (validJulianDayObj (Name := Nat)).toDasl),
     (102, (computeYMDObj (Name := Nat)).toDasl)]

def natOgBag : BagManifest Nat := ogLeafPairBag 201 202
def natOgStore : CasStore Nat :=
  CasStore.ofLists
    [(200, natOgBag.toDasl), (201, (get4Obj (Name := Nat)).toDasl),
     (202, (threadsafeObj (Name := Nat)).toDasl)]

theorem nat_julianDay_cut_end_to_end {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (bound : SqliteJulianDay.Bag.Call.Bound raw)
    (ready : SqliteJulianDay.Bag.Call.Ready raw pre)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := SqliteJulianDay.Bag.Call.stackSlot pre
    let w := SqliteJulianDay.Bag.Call.link slot tailEffects
    let trace := [SqliteJulianDay.Bag.Call.store slot, SqliteJulianDay.Bag.Call.load slot]
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.assemblyStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.irStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      final.core.rip = SqliteJulianDay.Bag.Call.continuation ∧
      final.core.read .rsp = pre.core.read .rsp ∧
      Memory.WritesOnly pre.memory final.memory slot 8 ∧
      validJulianDayCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
        some (some (.v32 ((final.core.read .rax).setWidth 32))) := by
  obtain ⟨witness, hchk, _, hcfg⟩ :=
    julianDay_cut_root_replay (store := natJulianStore) (rootName := 100) (vjName := 101)
      (cyName := 102) rfl rfl rfl
  have hsound := julianDay_dasl_cut_exec_sound hchk bound ready tailEffects
  obtain ⟨_, _, _, _, _, _, _, _, _, _, final, h1, h2, h3, h4, h5, h6⟩ := hsound
  rw [hcfg] at h6
  exact ⟨final, h1, h2, h3, h4, h5, h6⟩

theorem nat_ogLeafPair_end_to_end {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState}
    (loaded : Dyn.ExeLoaded (SqliteBufferLeaves.Og.file :: fs) (0#64 :: bs) ifn false res m.memory) :
    (∀ exit : Word,
      m.core.rip = BitVec.ofNat 64 SqliteTranslationRecord.threadsafeDecl.extent.va.toNat →
      PureLeaf.CallReady m exit →
      ∃ final,
        PureLeaf.FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
        Reaches Open9.step m final ∧
        final.core.rip = exit ∧
        final.memory = m.memory ∧
        (∀ xs, (final.core.read .rax).setWidth 32 = (PureLeaf.Canonical.Expr.literal 1#32).eval xs)) ∧
    (∀ exit : Word,
      BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address) exit →
      BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address)
        SqliteBufferLeaves.Og.get4.code m exit ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4) := by
  obtain ⟨witness, hchk, _, hpl, hbuf⟩ :=
    ogLeafPair_root_replay (store := natOgStore) (rootName := 200) (g4Name := 201)
      (tsName := 202) rfl rfl rfl
  have hsound := ogLeafPair_dasl_exeLoaded_sound hchk loaded
  obtain ⟨_, _, _, _, _, _, htsRun, hg4Run⟩ := hsound
  refine ⟨?_, ?_⟩
  · intro exit hrip hcall
    obtain ⟨final, hfr, ho9, hfrip, hmem, hrax, _⟩ := htsRun exit hrip hcall
    rw [hpl] at hrax
    exact ⟨final, hfr, ho9, hfrip, hmem, hrax⟩
  · intro exit hentry
    have ⟨heff, himp⟩ := hg4Run exit hentry
    rw [hbuf] at himp
    exact ⟨heff, himp⟩

/-! ### 2. Positive replays on the shared BDASL BLAKE3 fixture (`BdaslFixture.lean`) -/

theorem bdasl_julianDay_cut_replay :
    ∃ witness, checkJulianDayCutRoot BdaslFixture.julianDayStore BdaslFixture.julianDayCallBagCid =
        .ok witness ∧
      witness.manifest = BdaslFixture.julianDayCallManifest ∧
      witness.calleeCfg = validJulianDayCfg :=
  julianDay_cut_root_replay
    BdaslFixture.julianDayStore_readRoot
    BdaslFixture.julianDayStore_readValidJulianDay
    BdaslFixture.julianDayStore_readComputeYMD

theorem bdasl_julianDay_cut_end_to_end {raw : Silmaril.Formats.ELF.Bytes} {pre : MState}
    (bound : SqliteJulianDay.Bag.Call.Bound raw)
    (ready : SqliteJulianDay.Bag.Call.Ready raw pre)
    (tailEffects : List Silmaril.X86.MemEvent.Event) :
    let slot := SqliteJulianDay.Bag.Call.stackSlot pre
    let w := SqliteJulianDay.Bag.Call.link slot tailEffects
    let trace := [SqliteJulianDay.Bag.Call.store slot, SqliteJulianDay.Bag.Call.load slot]
    ∃ final,
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.assemblyStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      Run (Step.Within w.flatten (w.wiredStep (SqliteJulianDay.Bag.Call.irStep raw slot)))
        SqliteJulianDay.Bag.Call.caller pre trace none final ∧
      final.core.rip = SqliteJulianDay.Bag.Call.continuation ∧
      final.core.read .rsp = pre.core.read .rsp ∧
      Memory.WritesOnly pre.memory final.memory slot 8 ∧
      validJulianDayCfg.evalPure 4 [.v64 (pre.core.read .rdi)] =
        some (some (.v32 ((final.core.read .rax).setWidth 32))) := by
  obtain ⟨witness, hchk, _, hcfg⟩ := bdasl_julianDay_cut_replay
  have hsound := julianDay_dasl_cut_exec_sound hchk bound ready tailEffects
  obtain ⟨_, _, _, _, _, _, _, _, _, _, final, h1, h2, h3, h4, h5, h6⟩ := hsound
  rw [hcfg] at h6
  exact ⟨final, h1, h2, h3, h4, h5, h6⟩

theorem bdasl_ogLeafPair_replay :
    ∃ witness, checkOgLeafPairRoot BdaslFixture.ogLeafPairStore BdaslFixture.ogLeafPairBagCid =
        .ok witness ∧
      witness.manifest = BdaslFixture.ogLeafPairManifest ∧
      witness.threadsafePureLeaf = .literal 1#32 ∧
      witness.get4BufferIr = BufferLeaf.IR.recipe .get4 :=
  ogLeafPair_root_replay
    BdaslFixture.ogLeafPairStore_readRoot
    BdaslFixture.ogLeafPairStore_readGet4
    BdaslFixture.ogLeafPairStore_readThreadsafe

theorem bdasl_ogLeafPair_end_to_end {fs : List Blob} {bs : List Word}
    {ifn : Word → Option Word} {res : Word} {m : MState}
    (loaded : Dyn.ExeLoaded (SqliteBufferLeaves.Og.file :: fs) (0#64 :: bs) ifn false res m.memory) :
    (∀ exit : Word,
      m.core.rip = BitVec.ofNat 64 SqliteTranslationRecord.threadsafeDecl.extent.va.toNat →
      PureLeaf.CallReady m exit →
      ∃ final,
        PureLeaf.FirstReturn exit (m.core.read .rsp).toNat 1 m final ∧
        Reaches Open9.step m final ∧
        final.core.rip = exit ∧
        final.memory = m.memory ∧
        (∀ xs, (final.core.read .rax).setWidth 32 = (PureLeaf.Canonical.Expr.literal 1#32).eval xs)) ∧
    (∀ exit : Word,
      BufferLeaf.Entry m (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address) exit →
      BufferLeaf.Effect .get4 (0#64 + BitVec.ofNat 64 SqliteBufferLeaves.Og.get4.address)
        SqliteBufferLeaves.Og.get4.code m exit ∧
      BufferLeaf.IR.Implements (BufferLeaf.IR.recipe .get4) .get4) := by
  obtain ⟨witness, hchk, _, hpl, hbuf⟩ := bdasl_ogLeafPair_replay
  have hsound := ogLeafPair_dasl_exeLoaded_sound hchk loaded
  obtain ⟨_, _, _, _, _, _, htsRun, hg4Run⟩ := hsound
  refine ⟨?_, ?_⟩
  · intro exit hrip hcall
    obtain ⟨final, hfr, ho9, hfrip, hmem, hrax, _⟩ := htsRun exit hrip hcall
    rw [hpl] at hrax
    exact ⟨final, hfr, ho9, hfrip, hmem, hrax⟩
  · intro exit hentry
    have ⟨heff, himp⟩ := hg4Run exit hentry
    rw [hbuf] at himp
    exact ⟨heff, himp⟩

/-! ### 3. Fail-closed negative tests (bytes, ABI, opaque, relocs, IR, open imports, root/CAS/BDASL) -/

def mkResolved {Name : Type} {m : BagManifest Name} (hwf : m.WF)
    (entries : List (MemberEntry Name × FunctionObj Name))
    (hcov : entries.map Prod.fst = m.members) : ResolvedBag m :=
  ⟨hwf, entries, hcov⟩

/-- N1a: Wrong machine code bytes in `sqlite3_threadsafe` (with forged `ClaimRef`). -/
def wrongBytesThreadsafeObj : FunctionObj Nat :=
  { threadsafeObj with
    impl := .paired .x86_64 ⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ false threadsafeIrEnv }

theorem wrong_bytes_threadsafe_fails_closed :
    checkOgLeafPairBag
      (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongBytesThreadsafeObj)]
        rfl) =
      .error (.wrongBodyBytes threadsafeId) := by
  have hbytesNe : (⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ : ByteArray) ≠
      threadsafeSpec.expectedBytes := by decide +kernel
  have hmem : checkStrictPairedMember threadsafeSpec
      (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongBytesThreadsafeObj)]
        rfl) = .error (.wrongBodyBytes threadsafeId) := by
    unfold checkStrictPairedMember
    have hfind : (ogLeafPairBag (201 : Nat) 202).findMember? threadsafeSpec.id =
        some ⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩ := rfl
    have hlook : (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongBytesThreadsafeObj)]
        rfl).lookup threadsafeSpec.id = some wrongBytesThreadsafeObj := rfl
    have hty : wrongBytesThreadsafeObj.funcType = threadsafeSpec.expectedType := rfl
    have himpl : wrongBytesThreadsafeObj.impl =
        .paired .x86_64 ⟨#[0xb8, 0x02, 0x00, 0x00, 0x00, 0xc3]⟩ false threadsafeIrEnv := rfl
    rw [hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hbytesNe]
    rfl
  unfold checkOgLeafPairBag
  rw [hmem]

/-- N1b: Wrong machine code bytes in `validJulianDay` (with forged `ClaimRef`). -/
def wrongBytesValidJulianDayObj : FunctionObj Nat :=
  { validJulianDayObj with
    impl := .paired .x86_64 ⟨#[0x31, 0xc0, 0xc3]⟩ false validJulianDayIrEnv }

theorem wrong_bytes_validJulianDay_fails_closed :
    checkJulianDayCutBag
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .error (.wrongBodyBytes validJulianDayId) := by
  have hbytesNe : (⟨#[0x31, 0xc0, 0xc3]⟩ : ByteArray) ≠ validJulianDaySpec.expectedBytes := by
    decide +kernel
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) = .error (.wrongBodyBytes validJulianDayId) := by
    unfold checkStrictPairedMember
    have hfind : (julianDayCallBag (101 : Nat) 102).findMember? validJulianDaySpec.id =
        some ⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩ := rfl
    have hlook : (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            wrongBytesValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl).lookup validJulianDaySpec.id = some wrongBytesValidJulianDayObj := rfl
    have hty : wrongBytesValidJulianDayObj.funcType = validJulianDaySpec.expectedType := rfl
    have himpl : wrongBytesValidJulianDayObj.impl =
        .paired .x86_64 ⟨#[0x31, 0xc0, 0xc3]⟩ false validJulianDayIrEnv := rfl
    rw [hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hbytesNe]
    rfl
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N2: Wrong ABI / memory effect on `validJulianDay`. -/
def wrongAbiType : FuncType :=
  { (validJulianDayObj (Name := Unit)).funcType with
    abi := { (validJulianDayObj (Name := Unit)).funcType.abi with memoryEffect := .readWrite } }

def wrongAbiValidJulianDayObj : FunctionObj Nat :=
  { validJulianDayObj with funcType := wrongAbiType }

def wrongAbiBag : BagManifest Nat :=
  { natJulianBag with
    members :=
      [⟨validJulianDayId, wrongAbiType, 101⟩,
       ⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩]
    exports := [⟨"validJulianDay", validJulianDayId, none, "validJulianDay", wrongAbiType⟩] }

theorem wrongAbiBag_wf : wrongAbiBag.WF := by decide +kernel

theorem wrong_abi_validJulianDay_fails_closed :
    checkJulianDayCutBag
      (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, 101⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .error (.wrongAbi validJulianDayId) := by
  have htyNe : wrongAbiValidJulianDayObj.funcType ≠ validJulianDaySpec.expectedType := by decide
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, 101⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) = .error (.wrongAbi validJulianDayId) := by
    unfold checkStrictPairedMember
    have hfind : wrongAbiBag.findMember? validJulianDaySpec.id =
        some ⟨validJulianDayId, wrongAbiType, 101⟩ := rfl
    have hlook : (mkResolved wrongAbiBag_wf
        [(⟨validJulianDayId, wrongAbiType, 101⟩, wrongAbiValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl).lookup validJulianDaySpec.id = some wrongAbiValidJulianDayObj := rfl
    rw [hfind, hlook]
    dsimp only
    exact ite_eq_left_iff.mpr fun h => absurd htyNe h
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N3: Opaque body smuggling into behavioral callee `validJulianDay`. -/
def opaqueSmuggledCalleeObj : FunctionObj Nat :=
  { validJulianDayObj with
    impl := .ir (opaqueDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ []
      ⟨"claimed opaque replacement", "x86-64/et-rel"⟩) }

theorem opaque_smuggled_callee_fails_closed :
    checkJulianDayCutBag
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .error (.opaqueBodyNotAdmitted validJulianDayId) := by
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) = .error (.opaqueBodyNotAdmitted validJulianDayId) := by
    unfold checkStrictPairedMember
    have hfind : (julianDayCallBag (101 : Nat) 102).findMember? validJulianDaySpec.id =
        some ⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩ := rfl
    have hlook : (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            opaqueSmuggledCalleeObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl).lookup validJulianDaySpec.id = some opaqueSmuggledCalleeObj := rfl
    have hty : opaqueSmuggledCalleeObj.funcType = validJulianDaySpec.expectedType := rfl
    have himpl : opaqueSmuggledCalleeObj.impl =
        .ir (opaqueDialect.encodeEnvelope ⟨[.i64], [.i32]⟩ []
          ⟨"claimed opaque replacement", "x86-64/et-rel"⟩) := rfl
    rw [hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N4: Unexpected relocations on relocation-free leaf. -/
def relocValidJulianDayObj : FunctionObj Nat :=
  { validJulianDayObj with
    impl := .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) true validJulianDayIrEnv }

theorem relocations_present_fails_closed :
    checkJulianDayCutBag
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .error (.relocationsPresent validJulianDayId) := by
  have hmem : checkStrictPairedMember validJulianDaySpec
      (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) = .error (.relocationsPresent validJulianDayId) := by
    unfold checkStrictPairedMember
    have hfind : (julianDayCallBag (101 : Nat) 102).findMember? validJulianDaySpec.id =
        some ⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩ := rfl
    have hlook : (mkResolved (julianDayCallBag_wf 101 102)
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
            relocValidJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl).lookup validJulianDaySpec.id = some relocValidJulianDayObj := rfl
    have hty : relocValidJulianDayObj.funcType = validJulianDaySpec.expectedType := rfl
    have himpl : relocValidJulianDayObj.impl =
        .paired .x86_64 (bytesOfX86 SqliteJulianDay.object.body) true validJulianDayIrEnv := rfl
    rw [hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    rfl
  unfold checkJulianDayCutBag
  rw [hmem]

/-- N5: Mismatched strict IR body (`constI32 2` instead of `constI32 1`). -/
def wrongIrThreadsafeEnv : IrEnvelope Nat :=
  scalarExprDialect.encodeEnvelope ⟨[], [.i32]⟩ [pureNoMemExt] (.constI32 2)

def wrongIrThreadsafeObj : FunctionObj Nat :=
  { threadsafeObj with
    impl := .paired .x86_64 (bytesOfX86 SqliteAssembly.returnOne.bytes) false wrongIrThreadsafeEnv }

theorem wrong_ir_threadsafe_fails_closed :
    checkOgLeafPairBag
      (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongIrThreadsafeObj)]
        rfl) =
      .error (.irMismatch threadsafeId) := by
  have hdec : decodeIr .strict wrongIrThreadsafeEnv = .ok (.scalarExpr (.constI32 2)) := rfl
  have hirNe : DecodedIr.scalarExpr (.constI32 2) ≠ threadsafeSpec.expectedIr := by decide
  have hmem : checkStrictPairedMember threadsafeSpec
      (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongIrThreadsafeObj)]
        rfl) = .error (.irMismatch threadsafeId) := by
    unfold checkStrictPairedMember
    have hfind : (ogLeafPairBag (201 : Nat) 202).findMember? threadsafeSpec.id =
        some ⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩ := rfl
    have hlook : (mkResolved (ogLeafPairBag_wf 201 202)
        [(⟨get4Id, (get4Obj (Name := Nat)).funcType, 201⟩, get4Obj),
         (⟨threadsafeId, (threadsafeObj (Name := Nat)).funcType, 202⟩, wrongIrThreadsafeObj)]
        rfl).lookup threadsafeSpec.id = some wrongIrThreadsafeObj := rfl
    have hty : wrongIrThreadsafeObj.funcType = threadsafeSpec.expectedType := rfl
    have himpl : wrongIrThreadsafeObj.impl =
        .paired .x86_64 threadsafeSpec.expectedBytes false wrongIrThreadsafeEnv := rfl
    rw [hfind, hlook]
    dsimp only
    rw [hty, himpl]
    simp only [ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, hdec, hirNe]
    rfl
  unfold checkOgLeafPairBag
  rw [hmem]

/-- N6a: Unresolved import `datetimeError` dropped -> fails closed with `.missingOpenImport`. -/
def droppedImportBag : BagManifest Nat := { natJulianBag with imports := [] }

theorem droppedImportBag_wf : droppedImportBag.WF := by decide +kernel

theorem dropped_datetimeError_import_fails_closed :
    checkJulianDayCutBag
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩, validJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .error (.missingOpenImport "computeYMD+0x12b:datetimeError") := by
  have hcal : checkStrictPairedMember validJulianDaySpec
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩, validJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .ok ⟨⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩,
        validJulianDayObj, validJulianDayIrEnv, .scalarCfg validJulianDayCfg⟩ :=
    checkStrictPairedMember_eq_ok rfl rfl rfl rfl validJulianDayIr_strict_ok
  have hclr : checkOpaqueCaller computeYMDId (computeYMDObj (Name := Unit)).funcType
      (mkResolved droppedImportBag_wf
        [(⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩, validJulianDayObj),
         (⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩, computeYMDObj)]
        rfl) =
      .ok ⟨⟨computeYMDId, (computeYMDObj (Name := Nat)).funcType, 102⟩,
        computeYMDObj, computeYMDOpaque⟩ :=
    checkOpaqueCaller_eq_ok rfl rfl rfl rfl computeYMDIr_allowOpaque_ok
  have hwires : droppedImportBag.wires = [expectedJulianDayWire] := rfl
  have himp : checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b
      (some datetimeErrorId) "datetimeError" sysvPtrToVoidReadWrite .tail droppedImportBag =
      .error (.missingOpenImport "computeYMD+0x12b:datetimeError") := rfl
  unfold checkJulianDayCutBag
  rw [hcal, hclr, hwires]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [himp]

/-- N6b: Unresolved `datetimeError` site falsely closed by an extra wire. -/
def closedAsWireBag : BagManifest Nat :=
  { natJulianBag with
    wires := [expectedJulianDayWire, ⟨computeYMDId, 0x12b, validJulianDayId, .tail⟩] }

theorem closed_datetimeError_wire_rejected_by_openImport :
    checkOpenImport "computeYMD+0x12b:datetimeError" computeYMDId 0x12b (some datetimeErrorId)
      "datetimeError" sysvPtrToVoidReadWrite .tail closedAsWireBag =
      .error (.openImportClosedAsWire "computeYMD+0x12b:datetimeError") := rfl

/-- N7: Cross-bag mismatch. -/
theorem cross_bag_og_into_julianDay_fails_closed :
    ∃ rb, resolveBagRoot (some .strict) natOgStore 200 = .ok ⟨natOgBag, rb⟩ ∧
      checkJulianDayCutBag rb = .error (.missingMember validJulianDayId) := by
  obtain ⟨rb, hres, _, _⟩ :=
    ogLeafPairBag_resolves_strict (store := natOgStore) (rootName := 200) (get4Name := 201)
      (tsName := 202) rfl rfl rfl
  refine ⟨rb, hres, ?_⟩
  have hfind : natOgBag.findMember? validJulianDayId = none := rfl
  unfold checkJulianDayCutBag checkStrictPairedMember
  rw [show validJulianDaySpec.id = validJulianDayId from rfl, hfind]

theorem cross_bag_julianDay_into_og_fails_closed :
    ∃ rb, resolveBagRoot (some .allowOpaque) natJulianStore 100 = .ok ⟨natJulianBag, rb⟩ ∧
      checkOgLeafPairBag rb = .error (.missingMember threadsafeId) := by
  obtain ⟨rb, hres, _, _⟩ :=
    julianDayCallBag_resolves_allowOpaque (store := natJulianStore) (rootName := 100)
      (vjName := 101) (cyName := 102) rfl rfl rfl
  refine ⟨rb, hres, ?_⟩
  have hfind : natJulianBag.findMember? threadsafeId = none := rfl
  unfold checkOgLeafPairBag checkStrictPairedMember
  rw [show threadsafeSpec.id = threadsafeId from rfl, hfind]

/-- N8: Wrong/missing caller-pinned root name fails closed. -/
theorem wrong_root_fails_closed :
    checkJulianDayCutRoot natJulianStore 999 = .error (.resolveFailed (.missingRoot 999)) := rfl

/-- N9: Missing member block in store fails closed with `.danglingLink`. -/
def missingMemberStore : CasStore Nat :=
  CasStore.ofLists [(100, natJulianBag.toDasl), (102, (computeYMDObj (Name := Nat)).toDasl)]

theorem missing_member_in_store_fails_closed :
    checkJulianDayCutRoot missingMemberStore 100 =
      .error (.resolveFailed (.danglingLink validJulianDayId 101)) := by
  have h1 : resolveMember (some .allowOpaque) missingMemberStore
      ⟨validJulianDayId, (validJulianDayObj (Name := Nat)).funcType, 101⟩ =
      .error (.danglingLink validJulianDayId 101) := rfl
  have hbag : resolveBag (some .allowOpaque) missingMemberStore natJulianBag =
      .error (.danglingLink validJulianDayId 101) :=
    resolveBag_eq_error_of_members (julianDayCallBag_wf 101 102)
      (by simp [natJulianBag, julianDayCallBag, resolveMembers, h1])
  have hdr : resolveBagRoot (some .allowOpaque) missingMemberStore 100 =
      .error (.danglingLink validJulianDayId 101) := by
    unfold resolveBagRoot
    have hst : missingMemberStore.readObj 100 = .found natJulianBag.toDasl := rfl
    rw [hst]
    dsimp only
    rw [bagManifest_dasl_roundtrip]
    dsimp only
    rw [hbag]
  exact checkJulianDayCutRoot_eq_of_error hdr

/-- N10: BDASL raw-as-object confusion at root fails closed with `.invalidRootWire`. -/
def sampleRawCid : Silmaril.Formats.Dasl.Wire.BdaslCid :=
  mkBdaslBlake3RawCid BdaslFixture.julianDayCallBagDigest (by decide)

def rawRootBdaslStore : CasStore Silmaril.Formats.Dasl.Wire.BdaslCid :=
  casOfBdasl (readerOfList [(sampleRawCid, BdaslFixture.julianDayCallBagWire)])

theorem bdasl_raw_root_fails_closed :
    checkJulianDayCutRoot rawRootBdaslStore sampleRawCid =
      .error (.resolveFailed (.invalidRootWire sampleRawCid)) := by
  have hraw : bdaslBlobName sampleRawCid = true := rfl
  have hinv := casOfBdasl_readObj_raw_invalid
    (readerOfList [(sampleRawCid, BdaslFixture.julianDayCallBagWire)]) hraw
  have hdr : resolveBagRoot (some .allowOpaque) rawRootBdaslStore sampleRawCid =
      .error (.invalidRootWire sampleRawCid) := by
    unfold resolveBagRoot rawRootBdaslStore
    rw [hinv]
  exact checkJulianDayCutRoot_eq_of_error hdr

/-- N11: Malformed CBOR bytes at BDASL root fail closed with `.invalidRootWire`. -/
def malformedRootBdaslStore : CasStore Silmaril.Formats.Dasl.Wire.BdaslCid :=
  casOfBdasl (readerOfList [(BdaslFixture.julianDayCallBagCid, ⟨#[0x9f, 0xff]⟩)])

theorem bdasl_malformed_root_fails_closed :
    checkJulianDayCutRoot malformedRootBdaslStore BdaslFixture.julianDayCallBagCid =
      .error (.resolveFailed (.invalidRootWire BdaslFixture.julianDayCallBagCid)) := by
  have hbad : Silmaril.Formats.Dasl.Wire.Profile.bdasl.parse? ⟨#[0x9f, 0xff]⟩ = none := by
    decide +kernel
  have hobj : Silmaril.Formats.Dasl.Wire.Profile.bdasl.objectName
      BdaslFixture.julianDayCallBagCid = true := rfl
  have hst : malformedRootBdaslStore.readObj BdaslFixture.julianDayCallBagCid = .invalidWire := by
    unfold malformedRootBdaslStore casOfBdasl casOfWireProfile readerOfList
    simp [hobj, hbad]
  have hdr : resolveBagRoot (some .allowOpaque) malformedRootBdaslStore
      BdaslFixture.julianDayCallBagCid =
      .error (.invalidRootWire BdaslFixture.julianDayCallBagCid) := by
    unfold resolveBagRoot
    rw [hst]
  exact checkJulianDayCutRoot_eq_of_error hdr

end Silmaril.Elf.Corpus.SqliteDaslBag.Seam.Checks
