module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Machine.Ghidra.Varint.Codec.Fixture
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLengthSim

/-!
# Negative Controls & Structural Regression Checks for the VEX ↔ Ghidra Bridge

Kernel-checked (`rfl` / `decide +kernel`, complete proofs depending only on the standard
Lean axioms) regression suite covering:
1. Dynamic shifts without a statically proved `< width` bound (length & codec, widths 8/32/64,
   `Shr` & `Shl`, boundary tests 63/64 and 31/32, masked-temp preservation, and a VEX
   semantic-divergence witness).
2. Split-RET internal-PC hijacks (entry PCs, conditional exits, and fallthroughs in both
   length and codec, in both VEX → packet and packet → VEX directions, plus a VEX
   `.badPC` divergence witness).
3. Raw single-instruction vs block-packet separation (`size = 0`, `size > 15`, overlapping
   instruction spans, rejection of flattened multi-instruction `V → G` projections by the
   raw single-instruction converters, and malformed `LengthBlockPacket`/`CodecBlockPacket`
   mark spans).
4. Strict flat LibVEX IRSB well-formedness (nested expressions, non-atom `Put`/`Exit`/`Store`/
   `next`, unused invalid `types`, statements before the first `IMark`, gapped/zero/>15/
   nonzero-delta `IMark`s, and the real `opt_level=0` LibVEX control).
5. Positive strict flatness, SSA single-definition/def-before-use, and exact `IMark`
   preservation checks on every emitted length and codec fixture block.
-/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra

/-! ## Strict SSA checker for emitted VEX blocks (structural recursion for kernel reduction) -/

mutual
@[expose] def exprTmpIds : Vex.Raw.Expr → List Nat
  | .tmp id => [id]
  | .const _ _ | .get _ _ | .«opaque» _ _ => []
  | .op _ args | .ccall _ _ args => exprListTmpIds args
  | .load _ _ addr => exprTmpIds addr
  | .ite c t f => exprTmpIds c ++ exprTmpIds t ++ exprTmpIds f

@[expose] def exprListTmpIds : List Vex.Raw.Expr → List Nat
  | [] => []
  | e :: rest => exprTmpIds e ++ exprListTmpIds rest
end

@[expose] def checkBlockSSA (b : Vex.Raw.Block) : Bool :=
  let rec go (defined : List Nat) : List Vex.Raw.Stmt → Bool
    | [] => (exprTmpIds b.next).all defined.contains
    | st :: rest =>
      match st with
      | .mark _ _ _ => go defined rest
      | .wrTmp id rhs =>
        id < b.types.length && !defined.contains id &&
        (exprTmpIds rhs).all defined.contains &&
        go (id :: defined) rest
      | .put _ rhs =>
        (exprTmpIds rhs).all defined.contains && go defined rest
      | .store _ addr data =>
        (exprTmpIds addr).all defined.contains &&
        (exprTmpIds data).all defined.contains &&
        go defined rest
      | .abiHint base _ nia =>
        (exprTmpIds base).all defined.contains &&
        (exprTmpIds nia).all defined.contains &&
        go defined rest
      | .exit guard _ _ _ =>
        (exprTmpIds guard).all defined.contains && go defined rest
      | .«opaque» _ _ => false
  go [] b.statements

@[expose] def checkBlockWellFormed (b : Vex.Raw.Block) : Bool :=
  (VexToGhidra.checkFlatVexBlock b).isOk && checkBlockSSA b

/-! ## Concrete codec translated artifacts for regression and structural checks -/

@[expose] def vexCodecFixtureAsPackets : List CodecBlockPacket :=
  match vexToGhidraCodecPackets Fixture.vexCodecShortBlocks with
  | .ok ps => ps
  | .error _ => []

@[expose] def ghidraCodecFixtureAsVex : List Vex.Raw.Block :=
  match ghidraCodecToVex Codec.code with
  | .ok bs => bs
  | .error _ => []

@[expose] def codecRoundTripVGV : List Vex.Raw.Block :=
  match ghidraCodecPacketsToVex vexCodecFixtureAsPackets with
  | .ok bs => bs
  | .error _ => []

theorem vexCodecFixture_to_packets_ok :
    vexToGhidraCodecPackets Fixture.vexCodecShortBlocks = .ok vexCodecFixtureAsPackets := by
  have h : (vexToGhidraCodecPackets Fixture.vexCodecShortBlocks).isOk = true := by decide +kernel
  unfold vexCodecFixtureAsPackets
  cases htr : vexToGhidraCodecPackets Fixture.vexCodecShortBlocks with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

theorem ghidraCodecFixture_to_vex_ok :
    ghidraCodecToVex Codec.code = .ok ghidraCodecFixtureAsVex := by
  have h : (ghidraCodecToVex Codec.code).isOk = true := by
    set_option maxRecDepth 200000 in
    decide +kernel
  unfold ghidraCodecFixtureAsVex
  cases htr : ghidraCodecToVex Codec.code with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

theorem codecRoundTrip_VGV_ok :
    ghidraCodecPacketsToVex vexCodecFixtureAsPackets = .ok codecRoundTripVGV := by
  have h : (ghidraCodecPacketsToVex vexCodecFixtureAsPackets).isOk = true := by decide +kernel
  unfold codecRoundTripVGV
  cases htr : ghidraCodecPacketsToVex vexCodecFixtureAsPackets with
  | error _ => rw [htr] at h; cases h
  | ok _ => rfl

/-- Exact variable-length `IMark` preservation on `V → G → V` for the pinned codec short fixture. -/
theorem codecRoundTrip_VGV_exact_marks :
    codecRoundTripVGV.map extractBlockMarks = Fixture.vexCodecShortBlocks.map extractBlockMarks := by
  decide +kernel

/-! ## 1. Dynamic-shift counterexamples & boundary tests (Length & Codec) -/

/-- Minimal flat VEX block performing an unmasked dynamic shift `op(val, Iop_64to8(Get(RAX, 64)))`,
using only `RDI` and `RAX` so the block is in the guest-register domain of both length and codec. -/
def mkDynShiftBlock (op : String) (valW : Nat) : Vex.Raw.Block :=
  if valW == 64 then
    { address := 0
      types := [64, 64, 8, 64]
      statements :=
        [ .mark 0 3 0
        , .wrTmp 0 (.get Vex.offRDI 64)
        , .wrTmp 1 (.get Vex.offRAX 64)
        , .wrTmp 2 (.op "Iop_64to8" [.tmp 1])
        , .wrTmp 3 (.op op [.tmp 0, .tmp 2])
        , .put Vex.offRAX (.tmp 3) ]
      next := .const 64 3
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP }
  else if valW == 32 then
    { address := 0
      types := [64, 32, 64, 8, 32, 64]
      statements :=
        [ .mark 0 3 0
        , .wrTmp 0 (.get Vex.offRDI 64)
        , .wrTmp 1 (.op "Iop_64to32" [.tmp 0])
        , .wrTmp 2 (.get Vex.offRAX 64)
        , .wrTmp 3 (.op "Iop_64to8" [.tmp 2])
        , .wrTmp 4 (.op op [.tmp 1, .tmp 3])
        , .wrTmp 5 (.op "Iop_32Uto64" [.tmp 4])
        , .put Vex.offRAX (.tmp 5) ]
      next := .const 64 3
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP }
  else
    { address := 0
      types := [64, 8, 64, 8, 8, 64]
      statements :=
        [ .mark 0 3 0
        , .wrTmp 0 (.get Vex.offRDI 64)
        , .wrTmp 1 (.op "Iop_64to8" [.tmp 0])
        , .wrTmp 2 (.get Vex.offRAX 64)
        , .wrTmp 3 (.op "Iop_64to8" [.tmp 2])
        , .wrTmp 4 (.op op [.tmp 1, .tmp 3])
        , .wrTmp 5 (.op "Iop_8Uto64" [.tmp 4])
        , .put Vex.offRAX (.tmp 5) ]
      next := .const 64 3
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP }

/-- Flat VEX block performing a masked dynamic shift `t3 = And8(Iop_64to8(RAX), mask); op(val, t3)`. -/
def mkMaskedShiftBlock (op : String) (valW mask : Nat) : Vex.Raw.Block :=
  if valW == 64 then
    { address := 0
      types := [64, 64, 8, 8, 64]
      statements :=
        [ .mark 0 3 0
        , .wrTmp 0 (.get Vex.offRDI 64)
        , .wrTmp 1 (.get Vex.offRAX 64)
        , .wrTmp 2 (.op "Iop_64to8" [.tmp 1])
        , .wrTmp 3 (.op "Iop_And8" [.tmp 2, .const 8 mask])
        , .wrTmp 4 (.op op [.tmp 0, .tmp 3])
        , .put Vex.offRAX (.tmp 4) ]
      next := .const 64 3
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP }
  else
    { address := 0
      types := [64, 32, 64, 8, 8, 32, 64]
      statements :=
        [ .mark 0 3 0
        , .wrTmp 0 (.get Vex.offRDI 64)
        , .wrTmp 1 (.op "Iop_64to32" [.tmp 0])
        , .wrTmp 2 (.get Vex.offRAX 64)
        , .wrTmp 3 (.op "Iop_64to8" [.tmp 2])
        , .wrTmp 4 (.op "Iop_And8" [.tmp 3, .const 8 mask])
        , .wrTmp 5 (.op op [.tmp 1, .tmp 4])
        , .wrTmp 6 (.op "Iop_32Uto64" [.tmp 5])
        , .put Vex.offRAX (.tmp 6) ]
      next := .const 64 3
      jumpKind := "Ijk_Boring"
      ipOffset := Vex.offRIP }

/-- Masked-temp chain matching `ghidraToVex` output (`And64(_, mask)` → `Iop_64to8` → shift). -/
def mkGhidraShapeMaskedShiftBlock (op : String) (mask : Nat) : Vex.Raw.Block where
  address := 0
  types := [64, 64, 64, 8, 64]
  statements :=
    [ .mark 0 3 0
    , .wrTmp 0 (.get Vex.offRDI 64)
    , .wrTmp 1 (.get Vex.offRAX 64)
    , .wrTmp 2 (.op "Iop_And64" [.tmp 1, .const 64 mask])
    , .wrTmp 3 (.op "Iop_64to8" [.tmp 2])
    , .wrTmp 4 (.op op [.tmp 0, .tmp 3])
    , .put Vex.offRAX (.tmp 4) ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

-- Unmasked dynamic shifts MUST be rejected in both length and codec:
theorem neg_length_unmasked_shr64 :
    vexToGhidraLengthPackets [mkDynShiftBlock "Iop_Shr64" 64] =
      .error (.unboundedShift 64) := by rfl

theorem neg_length_unmasked_shr32 :
    vexToGhidraLengthPackets [mkDynShiftBlock "Iop_Shr32" 32] =
      .error (.unboundedShift 32) := by rfl

theorem neg_length_unmasked_shr8 :
    vexToGhidraLengthPackets [mkDynShiftBlock "Iop_Shr8" 8] =
      .error (.unboundedShift 8) := by rfl

theorem neg_codec_unmasked_shr64 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shr64" 64] =
      .error (.unboundedShift 64) := by rfl

theorem neg_codec_unmasked_shl64 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shl64" 64] =
      .error (.unboundedShift 64) := by rfl

theorem neg_codec_unmasked_shr32 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shr32" 32] =
      .error (.unboundedShift 32) := by rfl

theorem neg_codec_unmasked_shl32 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shl32" 32] =
      .error (.unboundedShift 32) := by rfl

theorem neg_codec_unmasked_shr8 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shr8" 8] =
      .error (.unboundedShift 8) := by rfl

theorem neg_codec_unmasked_shl8 :
    vexToGhidraCodecPackets [mkDynShiftBlock "Iop_Shl8" 8] =
      .error (.unboundedShift 8) := by rfl

-- Exact boundary 63 (accepted) vs 64 (rejected) on 64-bit shifts:
theorem pos_length_masked63_shr64 :
    (vexToGhidraLengthPackets [mkMaskedShiftBlock "Iop_Shr64" 64 63]).isOk = true := by
  decide +kernel

theorem neg_length_masked64_shr64 :
    vexToGhidraLengthPackets [mkMaskedShiftBlock "Iop_Shr64" 64 64] =
      .error (.unboundedShift 64) := by rfl

theorem pos_codec_masked63_shr64 :
    (vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shr64" 64 63]).isOk = true := by
  decide +kernel

theorem neg_codec_masked64_shr64 :
    vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shr64" 64 64] =
      .error (.unboundedShift 64) := by rfl

theorem pos_codec_masked63_shl64 :
    (vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shl64" 64 63]).isOk = true := by
  decide +kernel

theorem neg_codec_masked64_shl64 :
    vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shl64" 64 64] =
      .error (.unboundedShift 64) := by rfl

-- Exact boundary 31 (accepted) vs 32 (rejected) on 32-bit shifts:
theorem pos_length_masked31_shr32 :
    (vexToGhidraLengthPackets [mkMaskedShiftBlock "Iop_Shr32" 32 31]).isOk = true := by
  decide +kernel

theorem neg_length_masked32_shr32 :
    vexToGhidraLengthPackets [mkMaskedShiftBlock "Iop_Shr32" 32 32] =
      .error (.unboundedShift 32) := by rfl

theorem pos_codec_masked31_shr32 :
    (vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shr32" 32 31]).isOk = true := by
  decide +kernel

theorem neg_codec_masked32_shr32 :
    vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shr32" 32 32] =
      .error (.unboundedShift 32) := by rfl

theorem pos_codec_masked31_shl32 :
    (vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shl32" 32 31]).isOk = true := by
  decide +kernel

theorem neg_codec_masked32_shl32 :
    vexToGhidraCodecPackets [mkMaskedShiftBlock "Iop_Shl32" 32 32] =
      .error (.unboundedShift 32) := by rfl

-- Ghidra-emitted masked-temp shape (`And64(_, 63)` → `Iop_64to8` → shift) is preserved:
theorem pos_length_ghidra_masked_temp_shr64 :
    (vexToGhidraLengthPackets [mkGhidraShapeMaskedShiftBlock "Iop_Shr64" 63]).isOk = true := by
  decide +kernel

theorem pos_codec_ghidra_masked_temp_shl64 :
    (vexToGhidraCodecPackets [mkGhidraShapeMaskedShiftBlock "Iop_Shl64" 63]).isOk = true := by
  decide +kernel

/-- Semantic divergence witness: VEX faults on `rax = 64` for `Iop_Shr64`, whereas
unbounded lowering to Ghidra `INT_RIGHT` would silently return `0`. -/
theorem witness_dyn_shift_vex_faults_at_64 :
    Vex.execute .regOnly [mkDynShiftBlock "Iop_Shr64" 64] {} 2 0 { rdi := 1, rax := 64 } {} =
      .error (.shiftOutOfRange 64 64) := by rfl

/-! ## 2. Split-RET internal-PC hijack counterexamples (Length & Codec, both directions) -/

/-- Non-empty `Ijk_Ret` block at `bodyPc` (bodyLen = 4) with checked 7-statement LibVEX `RET`
suffix at internal `retPc = bodyPc + 4`. -/
def mkNonEmptyRetBlock (bodyPc : Nat) : Vex.Raw.Block where
  address := bodyPc
  types := [64, 64, 64, 64]
  statements :=
    [ .mark bodyPc 4 0
    , .put Vex.offRAX (.const 64 1)
    , .mark (bodyPc + 4) 1 0
    , .wrTmp 0 (.get Vex.offRSP 64)
    , .wrTmp 1 (.load .le 64 (.tmp 0))
    , .wrTmp 2 (.op "Iop_Add64" [.tmp 0, .const 64 8])
    , .put Vex.offRSP (.tmp 2)
    , .wrTmp 3 (.op "Iop_Sub64" [.tmp 2, .const 64 128])
    , .abiHint (.tmp 3) 128 (.tmp 1) ]
  next := .tmp 1
  jumpKind := "Ijk_Ret"
  ipOffset := Vex.offRIP

/-- Boring block at `pc` jumping directly (`next`) to `target`. -/
def mkJumpBlock (pc target : Nat) : Vex.Raw.Block where
  address := pc
  types := []
  statements := [.mark pc 2 0]
  next := .const 64 target
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

/-- Boring block at `pc` with conditional `.exit` to `exitTarget` and fallthrough `nextTarget`. -/
def mkCondExitBlock (pc exitTarget nextTarget : Nat) : Vex.Raw.Block where
  address := pc
  types := [64, 1]
  statements :=
    [ .mark pc 2 0
    , .wrTmp 0 (.get Vex.offRDI 64)
    , .wrTmp 1 (.op "Iop_CmpEQ64" [.tmp 0, .const 64 0])
    , .exit (.tmp 1) exitTarget "Ijk_Boring" Vex.offRIP ]
  next := .const 64 nextTarget
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

-- Length V → G rejects fallthrough and conditional exit targeting internal split-RET PC `0x24`:
theorem neg_length_vex_fallthrough_hits_internal_ret :
    vexToGhidraLengthPackets [mkJumpBlock 0x22 0x24, mkNonEmptyRetBlock 0x20] =
      .error (.targetHitsInternalRet 0x24) := by rfl

theorem neg_length_vex_exit_hits_internal_ret :
    vexToGhidraLengthPackets [mkCondExitBlock 0 0x24 2, mkNonEmptyRetBlock 0x20] =
      .error (.targetHitsInternalRet 0x24) := by rfl

-- Semantic divergence witness: VEX faults with `.badPC 0x24` when jumping into the split RET:
theorem witness_split_ret_vex_faults_bad_pc :
    Vex.execute .regOnly [mkCondExitBlock 0 0x24 2, mkNonEmptyRetBlock 0x20] {} 4 0 { rdi := 0 } {} =
      .error (.badPC 0x24) := by rfl

-- Length G-packets → V rejects CBRANCH and fallthrough targeting another packet's `retMark.pc`:
def mkSplitRetLengthPacket (bodyPc : Nat) : LengthBlockPacket where
  entry := bodyPc
  bodyMarks := [⟨bodyPc, 4⟩]
  retMark? := some ⟨bodyPc + 4, 1⟩
  instrs := [⟨bodyPc, 4, []⟩, ⟨bodyPc + 4, 1, VexToGhidra.ghidraLengthRetOps⟩]

theorem neg_length_packet_cbranch_hits_internal_ret :
    let p0 : LengthBlockPacket :=
      { entry := 0
        bodyMarks := [⟨0, 2⟩]
        retMark? := none
        instrs := [⟨0, 2, [.CBRANCH 0x24 (.k 1 1)]⟩] }
    ghidraLengthPacketsToVex [p0, mkSplitRetLengthPacket 0x20] =
      .error (.targetHitsInternalRet 0x24) := by rfl

theorem neg_length_packet_fallthrough_hits_internal_ret :
    let pHit : LengthBlockPacket :=
      { entry := 0x12
        bodyMarks := [⟨0x12, 2⟩]
        retMark? := none
        instrs := [⟨0x12, 2, []⟩] }
    ghidraLengthPacketsToVex [pHit, mkSplitRetLengthPacket 0x10] =
      .error (.targetHitsInternalRet 0x14) := by rfl

-- Codec V → G rejects internal split-RET colliding with codec entry points or jump/exit targets:
theorem neg_codec_vex_internal_ret_hits_putEntry :
    vexToGhidraCodecPackets [mkNonEmptyRetBlock (Codec.Entry.put.pc - 4)] =
      .error (.targetHitsInternalRet Codec.Entry.put.pc) := by rfl

theorem neg_codec_vex_internal_ret_hits_getEntry :
    vexToGhidraCodecPackets [mkNonEmptyRetBlock (Codec.Entry.get.pc - 4)] =
      .error (.targetHitsInternalRet Codec.Entry.get.pc) := by rfl

theorem neg_codec_vex_jump_hits_internal_ret :
    vexToGhidraCodecPackets [mkJumpBlock 0xc0 0xd4, mkNonEmptyRetBlock 0xd0] =
      .error (.targetHitsInternalRet 0xd4) := by rfl

theorem neg_codec_vex_exit_hits_internal_ret :
    vexToGhidraCodecPackets [mkCondExitBlock 0xc0 0xd4 0xc2, mkNonEmptyRetBlock 0xd0] =
      .error (.targetHitsInternalRet 0xd4) := by rfl

-- Codec G-packets → V rejects CBRANCH, fallthrough, and codec entry points hitting internal retMark:
def mkSplitRetCodecPacket (bodyPc : Nat) : CodecBlockPacket where
  entry := bodyPc
  bodyMarks := [⟨bodyPc, 4⟩]
  retMark? := some ⟨bodyPc + 4, 1⟩
  instrs := [⟨bodyPc, 4, []⟩, ⟨bodyPc + 4, 1, VexToGhidra.ghidraCodecRetOps⟩]

theorem neg_codec_packet_cbranch_hits_internal_ret :
    let p0 : CodecBlockPacket :=
      { entry := 0xc0
        bodyMarks := [⟨0xc0, 2⟩]
        retMark? := none
        instrs := [⟨0xc0, 2, [.CBRANCH 0xd4 (.k 1 1)]⟩] }
    ghidraCodecPacketsToVex [p0, mkSplitRetCodecPacket 0xd0] =
      .error (.targetHitsInternalRet 0xd4) := by rfl

theorem neg_codec_packet_entry_hits_internal_ret :
    ghidraCodecPacketsToVex [mkSplitRetCodecPacket (Codec.Entry.get.pc - 4)] =
      .error (.targetHitsInternalRet Codec.Entry.get.pc) := by rfl

/-- Self-target split-RET block: conditional exit inside the block jumps to its OWN
internal split-RET PC `bodyPc + 4`. -/
def mkSelfTargetRetBlock (bodyPc : Nat) : Vex.Raw.Block where
  address := bodyPc
  types := [64, 1, 64, 64, 64, 64]
  statements :=
    [ .mark bodyPc 4 0
    , .wrTmp 0 (.get Vex.offRDI 64)
    , .wrTmp 1 (.op "Iop_CmpEQ64" [.tmp 0, .const 64 0])
    , .exit (.tmp 1) (bodyPc + 4) "Ijk_Boring" Vex.offRIP
    , .mark (bodyPc + 4) 1 0
    , .wrTmp 2 (.get Vex.offRSP 64)
    , .wrTmp 3 (.load .le 64 (.tmp 2))
    , .wrTmp 4 (.op "Iop_Add64" [.tmp 2, .const 64 8])
    , .put Vex.offRSP (.tmp 4)
    , .wrTmp 5 (.op "Iop_Sub64" [.tmp 4, .const 64 128])
    , .abiHint (.tmp 5) 128 (.tmp 3) ]
  next := .tmp 3
  jumpKind := "Ijk_Ret"
  ipOffset := Vex.offRIP

/-- Boundary control (length): the UNCHECKED single-block helper permits self-target
split-RET, while the checked whole-program converter `vexToGhidraLengthPackets` rejects it. -/
theorem neg_length_self_target_split_ret_whole_program :
    (vexBlockToGhidraLengthPacket (mkSelfTargetRetBlock 0x20)).isOk = true ∧
    vexToGhidraLengthPackets [mkSelfTargetRetBlock 0x20] =
      .error (.targetHitsInternalRet 0x24) :=
  ⟨by decide +kernel, rfl⟩

/-- Boundary control (codec): the UNCHECKED single-block helper permits self-target
split-RET, while the checked whole-program converter `vexToGhidraCodecPackets` rejects it. -/
theorem neg_codec_self_target_split_ret_whole_program :
    (vexBlockToGhidraCodecPacket (mkSelfTargetRetBlock 0xd0)).isOk = true ∧
    vexToGhidraCodecPackets [mkSelfTargetRetBlock 0xd0] =
      .error (.targetHitsInternalRet 0xd4) :=
  ⟨by decide +kernel, rfl⟩

/-- Boundary control (length packet → VEX): UNCHECKED `ghidraLengthPacketToVex` permits
a self-targeting split-RET packet, while whole-program `ghidraLengthPacketsToVex` rejects it. -/
theorem neg_length_packet_self_target_split_ret :
    let p : LengthBlockPacket :=
      { entry := 0x20
        bodyMarks := [⟨0x20, 4⟩]
        retMark? := some ⟨0x24, 1⟩
        instrs := [⟨0x20, 4, [.CBRANCH 0x24 (.k 1 1)]⟩,
                   ⟨0x24, 1, VexToGhidra.ghidraLengthRetOps⟩] }
    (ghidraLengthPacketToVex p).isOk = true ∧
    ghidraLengthPacketsToVex [p] = .error (.targetHitsInternalRet 0x24) :=
  ⟨by decide +kernel, rfl⟩

/-- Boundary control (codec packet → VEX): UNCHECKED `ghidraCodecPacketToVex` permits
a self-targeting split-RET packet, while whole-program `ghidraCodecPacketsToVex` rejects it. -/
theorem neg_codec_packet_self_target_split_ret :
    let p : CodecBlockPacket :=
      { entry := 0xd0
        bodyMarks := [⟨0xd0, 4⟩]
        retMark? := some ⟨0xd4, 1⟩
        instrs := [⟨0xd0, 4, [.CBRANCH 0xd4 (.k 1 1)]⟩,
                   ⟨0xd4, 1, VexToGhidra.ghidraCodecRetOps⟩] }
    (ghidraCodecPacketToVex p).isOk = true ∧
    ghidraCodecPacketsToVex [p] = .error (.targetHitsInternalRet 0xd4) :=
  ⟨by decide +kernel, rfl⟩

/-- Boundary disclosure witness: whole-program packet conversion conservatively rejects
a dead `BRANCH` fallthrough whose syntactic `pc + size` collides with another packet's
internal `retMark?` (sound, non-total packet admission). -/
theorem witness_conservative_dead_branch_fallthrough_rejected :
    let pBranch : CodecBlockPacket :=
      { entry := 0xc2
        bodyMarks := [⟨0xc2, 2⟩]
        retMark? := none
        instrs := [⟨0xc2, 2, [.BRANCH 0x100]⟩] }
    let pRet : CodecBlockPacket :=
      { entry := 0xbc
        bodyMarks := [⟨0xbc, 8⟩]
        retMark? := some ⟨0xc4, 1⟩
        instrs := [⟨0xbc, 8, []⟩, ⟨0xc4, 1, VexToGhidra.ghidraCodecRetOps⟩] }
    ghidraCodecPacketsToVex [pBranch, pRet] = .error (.targetHitsInternalRet 0xc4) := by
  rfl

/-! ## 3. Instruction spans, overlapping inputs, and raw-vs-packet separation -/

theorem neg_raw_length_zero_size :
    ghidraLengthToVex [⟨0, 0, []⟩] = .error (.badMark 0 0 0) := by rfl

theorem neg_raw_length_over_15_size :
    ghidraLengthToVex [⟨0, 16, []⟩] = .error (.badMark 0 16 0) := by rfl

theorem neg_raw_length_overlapping :
    ghidraLengthToVex [⟨0, 4, []⟩, ⟨2, 3, []⟩] = .error (.overlappingInstruction 0 2) := by rfl

theorem neg_raw_codec_zero_size :
    ghidraCodecToVex [⟨0, 0, []⟩] = .error (.badMark 0 0 0) := by rfl

theorem neg_raw_codec_over_15_size :
    ghidraCodecToVex [⟨0, 16, []⟩] = .error (.badMark 0 16 0) := by rfl

theorem neg_raw_codec_overlapping :
    ghidraCodecToVex [⟨0, 4, []⟩, ⟨2, 3, []⟩] = .error (.overlappingInstruction 0 2) := by rfl

/-- Raw single-instruction `ghidraLengthToVex` rejects the flattened multi-instruction projection
of `vexLengthFixtureAsPackets` (requiring the explicit `LengthBlockPacket` API instead). -/
theorem neg_raw_length_rejects_flattened_vex_projection :
    (ghidraLengthToVex vexLengthFixtureAsGhidra).isOk = false := by decide +kernel

/-- Raw single-instruction `ghidraCodecToVex` rejects the flattened multi-instruction projection
of `vexCodecFixtureAsPackets` (requiring the explicit `CodecBlockPacket` API instead). -/
theorem neg_raw_codec_rejects_flattened_vex_projection :
    (ghidraCodecToVex (codecPacketsToInstrs vexCodecFixtureAsPackets)).isOk = false := by
  decide +kernel

theorem neg_length_packet_empty_marks :
    ghidraLengthPacketsToVex [{ entry := 0, bodyMarks := [], retMark? := none, instrs := [⟨0, 4, []⟩] }] =
      .error .badPacketMarks := by rfl

theorem neg_length_packet_gapped_marks :
    ghidraLengthPacketsToVex [{ entry := 0, bodyMarks := [⟨0, 2⟩, ⟨3, 2⟩], retMark? := none, instrs := [⟨0, 5, []⟩] }] =
      .error (.nonContiguousMarks 2 3) := by rfl

theorem neg_length_packet_over_15_mark :
    ghidraLengthPacketsToVex [{ entry := 0, bodyMarks := [⟨0, 16⟩], retMark? := none, instrs := [⟨0, 16, []⟩] }] =
      .error (.badMark 0 16 0) := by rfl

theorem neg_length_packet_discontinuous_ret_mark :
    let pkt : LengthBlockPacket :=
      { entry := 0
        bodyMarks := [⟨0, 4⟩]
        retMark? := some ⟨5, 1⟩
        instrs := [⟨0, 4, []⟩, ⟨5, 1, VexToGhidra.ghidraLengthRetOps⟩] }
    ghidraLengthPacketsToVex [pkt] = .error (.nonContiguousMarks 4 5) := by rfl

theorem neg_codec_packet_gapped_marks :
    ghidraCodecPacketsToVex [{ entry := 0, bodyMarks := [⟨0, 2⟩, ⟨3, 2⟩], retMark? := none, instrs := [⟨0, 5, []⟩] }] =
      .error (.nonContiguousMarks 2 3) := by rfl

theorem neg_codec_packet_discontinuous_ret_mark :
    let pkt : CodecBlockPacket :=
      { entry := 0
        bodyMarks := [⟨0, 4⟩]
        retMark? := some ⟨5, 1⟩
        instrs := [⟨0, 4, []⟩, ⟨5, 1, VexToGhidra.ghidraCodecRetOps⟩] }
    ghidraCodecPacketsToVex [pkt] = .error (.nonContiguousMarks 4 5) := by rfl

/-! ## 4. Strict flat LibVEX IRSB well-formedness controls (Length & Codec) -/

def nonFlatWrTmpBlock : Vex.Raw.Block where
  address := 0
  types := [64]
  statements :=
    [ .mark 0 3 0
    , .wrTmp 0 (.op "Iop_Add64" [.op "Iop_Add64" [.const 64 1, .const 64 2], .const 64 3]) ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def nonFlatPutBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements :=
    [ .mark 0 3 0
    , .put Vex.offRAX (.op "Iop_Add64" [.const 64 1, .const 64 2]) ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def nonFlatExitBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements :=
    [ .mark 0 3 0
    , .exit (.op "Iop_CmpEQ64" [.const 64 1, .const 64 1]) 10 "Ijk_Boring" Vex.offRIP ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def nonFlatStoreBlock : Vex.Raw.Block where
  address := 0
  types := [64]
  statements :=
    [ .mark 0 3 0
    , .wrTmp 0 (.get Vex.offRDI 64)
    , .store .le (.op "Iop_Add64" [.tmp 0, .const 64 1]) (.const 8 7) ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def unusedBadTypeBlock : Vex.Raw.Block where
  address := 0
  types := [64, 128]
  statements :=
    [ .mark 0 3 0
    , .wrTmp 0 (.const 64 1) ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def stmtBeforeMarkBlock : Vex.Raw.Block where
  address := 0
  types := [64]
  statements :=
    [ .wrTmp 0 (.const 64 1)
    , .mark 0 3 0 ]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def gappedMarkBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements := [.mark 0 3 0, .mark 5 2 0]
  next := .const 64 7
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def zeroLenMarkBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements := [.mark 0 0 0]
  next := .const 64 0
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def over15MarkBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements := [.mark 0 16 0]
  next := .const 64 16
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

def nonzeroDeltaMarkBlock : Vex.Raw.Block where
  address := 0
  types := []
  statements := [.mark 0 3 1]
  next := .const 64 3
  jumpKind := "Ijk_Boring"
  ipOffset := Vex.offRIP

theorem neg_length_nonflat_wrtmp :
    vexToGhidraLengthPackets [nonFlatWrTmpBlock] = .error .nonFlatIR := by rfl

theorem neg_codec_nonflat_wrtmp :
    vexToGhidraCodecPackets [nonFlatWrTmpBlock] = .error .nonFlatIR := by rfl

theorem neg_length_nonflat_put :
    vexToGhidraLengthPackets [nonFlatPutBlock] = .error .nonFlatIR := by rfl

theorem neg_codec_nonflat_put :
    vexToGhidraCodecPackets [nonFlatPutBlock] = .error .nonFlatIR := by rfl

/-- Boundary disclosure witness: UNCHECKED `Vex.execBlock` executes a non-flat block
without rejecting it (it is an internal stepper, NOT a flat-IR validator); checked
whole-program translators fail closed with `.nonFlatIR`. -/
theorem witness_execBlock_is_not_a_validator :
    (Vex.execBlock .regOnly {} nonFlatPutBlock {} {}).isOk = true ∧
    vexToGhidraLengthPackets [nonFlatPutBlock] = .error .nonFlatIR ∧
    vexToGhidraCodecPackets [nonFlatPutBlock] = .error .nonFlatIR :=
  ⟨rfl, rfl, rfl⟩

theorem neg_length_nonflat_exit :
    vexToGhidraLengthPackets [nonFlatExitBlock] = .error .nonFlatIR := by rfl

theorem neg_codec_nonflat_exit :
    vexToGhidraCodecPackets [nonFlatExitBlock] = .error .nonFlatIR := by rfl

theorem neg_codec_nonflat_store :
    vexToGhidraCodecPackets [nonFlatStoreBlock] = .error .nonFlatIR := by rfl

theorem neg_length_unused_bad_type :
    vexToGhidraLengthPackets [unusedBadTypeBlock] = .error (.badWidth 128) := by rfl

theorem neg_codec_unused_bad_type :
    vexToGhidraCodecPackets [unusedBadTypeBlock] = .error (.badWidth 128) := by rfl

theorem neg_length_stmt_before_mark :
    vexToGhidraLengthPackets [stmtBeforeMarkBlock] = .error .stmtBeforeFirstMark := by rfl

theorem neg_codec_stmt_before_mark :
    vexToGhidraCodecPackets [stmtBeforeMarkBlock] = .error .stmtBeforeFirstMark := by rfl

theorem neg_length_gapped_mark :
    vexToGhidraLengthPackets [gappedMarkBlock] = .error (.nonContiguousMarks 3 5) := by rfl

theorem neg_codec_gapped_mark :
    vexToGhidraCodecPackets [gappedMarkBlock] = .error (.nonContiguousMarks 3 5) := by rfl

theorem neg_length_zero_mark :
    vexToGhidraLengthPackets [zeroLenMarkBlock] = .error (.badMark 0 0 0) := by rfl

theorem neg_length_over15_mark :
    vexToGhidraLengthPackets [over15MarkBlock] = .error (.badMark 0 16 0) := by rfl

theorem neg_length_nonzero_delta_mark :
    vexToGhidraLengthPackets [nonzeroDeltaMarkBlock] = .error (.badMark 0 3 1) := by rfl

/-- Real LibVEX `opt_level=0` control block is cleanly rejected (contains unoptimized
expressions outside the certified fragment, failing closed). -/
theorem neg_length_opt0_control_rejected :
    (vexToGhidraLengthPackets [Fixture.lengthBlock0Opt0]).isOk = false := by decide +kernel

/-! ## 5. Positive strict flatness & SSA checks on ALL fixture and emitted VEX blocks -/

theorem pos_vexLengthBlocks_well_formed :
    Fixture.vexLengthBlocks.all checkBlockWellFormed = true := by decide +kernel

theorem pos_ghidraLengthFixtureAsVex_well_formed :
    ghidraLengthFixtureAsVex.all checkBlockWellFormed = true := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem pos_lengthRoundTripVGV_well_formed :
    lengthRoundTripVGV.all checkBlockWellFormed = true := by decide +kernel

theorem pos_vexCodecShortBlocks_well_formed :
    Fixture.vexCodecShortBlocks.all checkBlockWellFormed = true := by decide +kernel

theorem pos_ghidraCodecFixtureAsVex_well_formed :
    ghidraCodecFixtureAsVex.all checkBlockWellFormed = true := by
  set_option maxRecDepth 200000 in
  decide +kernel

theorem pos_codecRoundTripVGV_well_formed :
    codecRoundTripVGV.all checkBlockWellFormed = true := by decide +kernel

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Checks
