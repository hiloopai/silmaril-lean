module

public import CodecOracleOverlay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Negative & Mutation Controls for the Isolated Sail Short-Codec Oracle Overlay

Kernel-checked controls verifying:
1. Exact 784-byte code binding: single-byte opcode mutations (byte 193 `put` entry `cmp` opcode,
   byte 274 `get` entry `movsx` opcode), single-byte immediate mutations (byte 195 `put` `0x7f`
   threshold, byte 280 `get` return-count immediate `1`), and an unused tail-byte mutation
   (byte 783 outside all executed windows) are all rejected by `CodecOracle.invokeOn` (`= none`)
   and `AdmitsCodecBridge` — leaving the original oracle tables (`CodecOracle.put1/put2/get1/get2`)
   and `CodecOracle.snapshotBytes` completely unchanged.
2. Mutated VEX short-codec candidate (`codecBlock216` return count `2 → 3`) is rejected by
   `AdmitsCodecBridge` and concretely witnessed to diverge from `CodecOracle.invoke` at
   `put 128` on `CodecOracle.witness`.
3. Honest scope boundary: non-short `put 16384` (helper path) is rejected by `CodecOracle.select`
   and outside the 9-block short VEX codec (`Vex.invokeCodec` hits `.missingBlock 0`).
4. Transitive axiom audit: all exported overlay theorems depend exclusively on
   `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Silmaril.VexGhidra.CodecOracleOverlay.Checks

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.CodecOracle
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

/-! ## Helper: rejecting any code ≠ `CodecOracle.image` from `AdmitsCodecBridge` -/

theorem neg_admits_of_ne_image {code : List Nat} (hne : code ≠ CodecOracle.image)
    {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket} :
    ¬ AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg := by
  intro h
  have hEq : code = CodecOracle.image :=
    (Option.some.inj (h.bytes_eq.symm.trans CodecOracle.parsed_fixture)).trans
      CodecOracle.image_eq.symm
  exact hne hEq

/-! ## 1. Single-byte opcode mutations (original snapshot & tables unchanged) -/

/-- Mutate byte 193 (`cmp` opcode `0x83 → 0x82` at `put` entry PC 192). -/
@[expose] def mutatedPutOpcode193 : List Nat := CodecOracle.image.set 193 0x82

theorem mutatedPutOpcode193_ne : mutatedPutOpcode193 ≠ CodecOracle.image := by
  intro h
  have h193 := congrArg (fun l => l[193]?) h
  revert h193
  rw [mutatedPutOpcode193, CodecOracle.image_eq]
  decide

theorem neg_put_opcode193_invoke :
    CodecOracle.invokeOn mutatedPutOpcode193 (.put 128) CodecOracle.witness = none :=
  CodecOracle.changed_image mutatedPutOpcode193_ne (.put 128) CodecOracle.witness

theorem neg_put_opcode193_admits {vp gp gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge mutatedPutOpcode193 vp gp gVex vGhidra vgv gvg :=
  neg_admits_of_ne_image mutatedPutOpcode193_ne

/-- Mutate byte 274 (`movsx` opcode `0xbe → 0xbf` at `get` entry PC 272). -/
@[expose] def mutatedGetOpcode274 : List Nat := CodecOracle.image.set 274 0xbf

theorem mutatedGetOpcode274_ne : mutatedGetOpcode274 ≠ CodecOracle.image := by
  intro h
  have h274 := congrArg (fun l => l[274]?) h
  revert h274
  rw [mutatedGetOpcode274, CodecOracle.image_eq]
  decide

theorem neg_get_opcode274_invoke :
    CodecOracle.invokeOn mutatedGetOpcode274 .get CodecOracle.witness = none :=
  CodecOracle.changed_image mutatedGetOpcode274_ne .get CodecOracle.witness

theorem neg_get_opcode274_admits {vp gp gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge mutatedGetOpcode274 vp gp gVex vGhidra vgv gvg :=
  neg_admits_of_ne_image mutatedGetOpcode274_ne

/-! ## 2. Single-byte immediate & tail-byte mutations (original snapshot & tables unchanged) -/

/-- Mutate byte 195 (`cmp rsi, 0x7f` threshold immediate `0x7f → 0x3f` at `put` entry). -/
@[expose] def mutatedPutImm195 : List Nat := CodecOracle.image.set 195 0x3f

theorem mutatedPutImm195_ne : mutatedPutImm195 ≠ CodecOracle.image := by
  intro h
  have h195 := congrArg (fun l => l[195]?) h
  revert h195
  rw [mutatedPutImm195, CodecOracle.image_eq]
  decide

theorem neg_put_imm195_invoke :
    CodecOracle.invokeOn mutatedPutImm195 (.put 64) CodecOracle.witness = none :=
  CodecOracle.changed_image mutatedPutImm195_ne (.put 64) CodecOracle.witness

theorem neg_put_imm195_admits {vp gp gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge mutatedPutImm195 vp gp gVex vGhidra vgv gvg :=
  neg_admits_of_ne_image mutatedPutImm195_ne

/-- Mutate byte 280 (`mov edx, 1` return-count immediate `0x01 → 0x02` at `get` entry). -/
@[expose] def mutatedGetImm280 : List Nat := CodecOracle.image.set 280 0x02

theorem mutatedGetImm280_ne : mutatedGetImm280 ≠ CodecOracle.image := by
  intro h
  have h280 := congrArg (fun l => l[280]?) h
  revert h280
  rw [mutatedGetImm280, CodecOracle.image_eq]
  decide

theorem neg_get_imm280_invoke :
    CodecOracle.invokeOn mutatedGetImm280 .get CodecOracle.witness = none :=
  CodecOracle.changed_image mutatedGetImm280_ne .get CodecOracle.witness

theorem neg_get_imm280_admits {vp gp gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge mutatedGetImm280 vp gp gVex vGhidra vgv gvg :=
  neg_admits_of_ne_image mutatedGetImm280_ne

/-- Mutate byte 783 (unused tail byte `0xff → 0x00` outside all executed short windows). -/
@[expose] def mutatedTailByte783 : List Nat := CodecOracle.image.set 783 0x00

set_option maxRecDepth 4096 in
theorem mutatedTailByte783_ne : mutatedTailByte783 ≠ CodecOracle.image := by
  intro h
  have h783 := congrArg (fun l => l[783]?) h
  revert h783
  rw [mutatedTailByte783, CodecOracle.image_eq]
  decide

theorem neg_tail_byte783_invoke :
    CodecOracle.invokeOn mutatedTailByte783 (.put 0) CodecOracle.witness = none :=
  CodecOracle.changed_image mutatedTailByte783_ne (.put 0) CodecOracle.witness

theorem neg_tail_byte783_admits {vp gp gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge mutatedTailByte783 vp gp gVex vGhidra vgv gvg :=
  neg_admits_of_ne_image mutatedTailByte783_ne

/-! ## 3. Mutated short VEX candidate control & semantic divergence witness -/

/-- Mutate `codecBlock216` (`put` 2-byte path): replace `.put 16 (.const 64 0x2)` with
`.put 16 (.const 64 0x3)` (returns count `3` instead of `2`, leaving bytes untouched). -/
@[expose] def mutateRetCountStmt : Vex.Raw.Stmt → Vex.Raw.Stmt
  | .put 16 (.const 64 2) => .put 16 (.const 64 3)
  | s => s

@[expose] def mutatedVexCodecShortBlocks : List Vex.Raw.Block :=
  Fixture.vexCodecShortBlocks.map fun b =>
    if b.address == 0xd8 then { b with statements := b.statements.map mutateRetCountStmt } else b

set_option maxRecDepth 8192 in
/-- Semantic divergence witness: at `put 128` on `CodecOracle.witness`, the mutated VEX
block returns count `3`, whereas the Sail oracle and all six certified artifacts return `2`. -/
theorem witness_mutated_vex_diverges_from_oracle :
    (Vex.invokeCodec mutatedVexCodecShortBlocks .put CodecOracle.layout 128 CodecOracle.witness
      4).map Prod.fst = .ok 3 ∧
    (CodecOracle.invoke (.put 128) CodecOracle.witness).map Prod.fst = some 2 := by
  constructor
  · rfl
  · have hback : Backing CodecOracle.witness := CodecOracle.ready_inhabited.2.1
    obtain ⟨n, t, hinv, _, _, hspec⟩ := retirement_spec hback
      (Input.put (by decide : (128 : UInt64).toNat < 16384))
    have h2 : (Short.putSpec 128 CodecOracle.witness CodecOracle.layout).map Prod.fst = .ok 2 := rfl
    rw [hspec] at h2
    cases h2
    rw [hinv]; rfl

set_option maxRecDepth 8192 in
theorem neg_mutated_vex_rejected_by_admits {gVex vGhidra vgv gvg} :
    ¬ AdmitsCodecBridge CodecOracle.image mutatedVexCodecShortBlocks Codec.code
      gVex vGhidra vgv gvg := by
  intro h
  have hmut := witness_mutated_vex_diverges_from_oracle.1
  rw [h.vex_eq] at hmut
  have hreal : (Vex.invokeCodec Fixture.vexCodecShortBlocks .put CodecOracle.layout 128
      CodecOracle.witness 4).map Prod.fst = .ok 2 := rfl
  rw [hreal] at hmut
  cases hmut

/-! ## 4. Honest scope boundary witness (non-short `put 16384` helper path) -/

/-- `put 16384` exceeds the 14-bit short domain: `CodecOracle.select` rejects it (`none`),
and the 9-block short VEX codec stops at missing helper entry `0`. -/
theorem witness_nonshort_put_out_of_scope :
    CodecOracle.select (.put 16384) CodecOracle.witness = none ∧
    Vex.invokeCodec Fixture.vexCodecShortBlocks .put CodecOracle.layout 16384
      CodecOracle.witness 4 = .error (.badPC 0) :=
  ⟨rfl, rfl⟩

/-! ## 5. Transitive axiom audit -/

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``admitted_pinned,
      ``bound_image_length,
      ``sail_codec_all_six_agree,
      ``sail_codec_call_iff,
      ``sail_codec_runs_iff_all,
      ``sail_codec_short_order_roundtrips,
      ``sail_codec_put_get_roundtrip,
      ``sail_codec_strict_pair_roundtrips,
      ``neg_put_opcode193_invoke,
      ``neg_put_opcode193_admits,
      ``neg_get_opcode274_invoke,
      ``neg_get_opcode274_admits,
      ``neg_put_imm195_invoke,
      ``neg_put_imm195_admits,
      ``neg_get_imm280_invoke,
      ``neg_get_imm280_admits,
      ``neg_tail_byte783_invoke,
      ``neg_tail_byte783_admits,
      ``witness_mutated_vex_diverges_from_oracle,
      ``neg_mutated_vex_rejected_by_admits,
      ``witness_nonshort_put_out_of_scope
    ] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
    Lean.logInfo m!"OK {name}: axioms = {used}"

end Silmaril.VexGhidra.CodecOracleOverlay.Checks
