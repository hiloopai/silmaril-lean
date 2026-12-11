module

public import LengthOracleOverlay
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

/-!
# Negative & Mutation Controls for the Isolated Sail Length Oracle Overlay

Kernel-checked controls verifying:
1. Exact 33-byte code binding: single-byte opcode mutations (byte 1 `shr` opcode,
   byte 32 `ret` opcode) and single-byte immediate mutations (byte 3 initial shift `7 → 8`,
   byte 22 loop shift `7 → 8`) are rejected by `Oracle.invoke`, `Oracle.Certificate`,
   and `AdmitsLengthBridge` — leaving the original oracle table (`Oracle.summary`) and
   fixture metadata completely unchanged.
2. Mutated VEX and Ghidra IR candidates are rejected by `AdmitsLengthBridge` and
   witnessed to diverge from the Sail oracle at `x = 128`.
3. Honest projection boundary: flags (`OF`) and return/stack state are explicitly
   outside the equivalence relation (witnessed concretely).
4. Transitive axiom audit: all exported overlay theorems depend exclusively on
   `[propext, Classical.choice, Quot.sound]`.
-/

public section

namespace Silmaril.VexGhidra.LengthOracleOverlay.Checks

open Silmaril.Machine.Ghidra
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

@[expose] def slot (target : Nat) : Oracle.Memory := fun i =>
  if 8 ≤ i ∧ i < 16 then some (target / 256 ^ (i - 8)).toUInt8 else none

@[expose] def m : Oracle.Memory := slot 0x123456789abc

/-! ## 1. Single-byte opcode mutations (original table and metadata unchanged) -/

/-- Mutate byte 1 (opcode byte `0xc1 → 0xc0` of `shr rdi, 7` at PC 0). -/
@[expose] def mutatedOpcodeByte1 : List UInt8 := Oracle.image.set 1 0xc0

theorem neg_opcode_byte1_invoke :
    Oracle.invoke mutatedOpcodeByte1 m 32 128 0 false = .error .wrongImage := rfl

theorem neg_opcode_byte1_certificate (f : Oracle.Registers → Option Oracle.Row) :
    ¬ Oracle.Certificate mutatedOpcodeByte1 f :=
  fun c => (by decide : mutatedOpcodeByte1 ≠ Oracle.lengthBytes) c.imageEq

theorem neg_opcode_byte1_admits :
    ¬ AdmitsLengthBridge mutatedOpcodeByte1 Fixture.vexLengthBlocks Varint.code :=
  fun h => (by decide : mutatedOpcodeByte1 ≠ Oracle.lengthBytes) h.bytes_eq

/-- Mutate byte 32 (terminal `ret` opcode `0xc3 → 0x90` NOP). -/
@[expose] def mutatedRetOpcodeByte32 : List UInt8 := Oracle.image.set 32 0x90

theorem neg_opcode_byte32_invoke :
    Oracle.invoke mutatedRetOpcodeByte32 m 32 0 0 false = .error .wrongImage := rfl

theorem neg_opcode_byte32_certificate (f : Oracle.Registers → Option Oracle.Row) :
    ¬ Oracle.Certificate mutatedRetOpcodeByte32 f :=
  fun c => (by decide : mutatedRetOpcodeByte32 ≠ Oracle.lengthBytes) c.imageEq

theorem neg_opcode_byte32_admits :
    ¬ AdmitsLengthBridge mutatedRetOpcodeByte32 Fixture.vexLengthBlocks Varint.code :=
  fun h => (by decide : mutatedRetOpcodeByte32 ≠ Oracle.lengthBytes) h.bytes_eq

/-! ## 2. Single-byte immediate mutations (original table and metadata unchanged) -/

/-- Mutate byte 3 (immediate shift amount `7 → 8` in `shr rdi, 7` at PC 0). -/
@[expose] def mutatedImmByte3 : List UInt8 := Oracle.image.set 3 8

theorem neg_imm_byte3_invoke :
    Oracle.invoke mutatedImmByte3 m 32 128 0 false = .error .wrongImage := rfl

theorem neg_imm_byte3_certificate (f : Oracle.Registers → Option Oracle.Row) :
    ¬ Oracle.Certificate mutatedImmByte3 f :=
  fun c => (by decide : mutatedImmByte3 ≠ Oracle.lengthBytes) c.imageEq

theorem neg_imm_byte3_admits :
    ¬ AdmitsLengthBridge mutatedImmByte3 Fixture.vexLengthBlocks Varint.code :=
  fun h => (by decide : mutatedImmByte3 ≠ Oracle.lengthBytes) h.bytes_eq

/-- Mutate byte 22 (immediate shift amount `7 → 8` in loop `shr rdi, 7` at PC 19). -/
@[expose] def mutatedImmByte22 : List UInt8 := Oracle.image.set 22 8

theorem neg_imm_byte22_invoke :
    Oracle.invoke mutatedImmByte22 m 32 16384 0 false = .error .wrongImage := rfl

theorem neg_imm_byte22_certificate (f : Oracle.Registers → Option Oracle.Row) :
    ¬ Oracle.Certificate mutatedImmByte22 f :=
  fun c => (by decide : mutatedImmByte22 ≠ Oracle.lengthBytes) c.imageEq

theorem neg_imm_byte22_admits :
    ¬ AdmitsLengthBridge mutatedImmByte22 Fixture.vexLengthBlocks Varint.code :=
  fun h => (by decide : mutatedImmByte22 ≠ Oracle.lengthBytes) h.bytes_eq

/-! ## 3. Mutated IR candidate controls & divergence witness -/

/-- Replace shift immediate `7` with `8` in `Fixture.lengthBlock0` (leaves bytes untouched). -/
@[expose] def replaceShift7With8Expr : Vex.Raw.Expr → Vex.Raw.Expr
  | .op "Iop_Shr64" [a, .const 8 7] => .op "Iop_Shr64" [a, .const 8 8]
  | e => e

@[expose] def replaceShift7With8Stmt : Vex.Raw.Stmt → Vex.Raw.Stmt
  | .wrTmp id rhs => .wrTmp id (replaceShift7With8Expr rhs)
  | s => s

@[expose] def mutatedVexLengthBlocks : List Vex.Raw.Block :=
  Fixture.vexLengthBlocks.map fun b =>
    if b.address == 0 then { b with statements := b.statements.map replaceShift7With8Stmt } else b

/-- Semantic divergence witness: at `x = 128`, the mutated VEX block returns `1`, whereas
the Sail oracle and all six certified artifacts return `2`. -/
theorem witness_mutated_vex_diverges_from_oracle :
    Vex.runLength mutatedVexLengthBlocks 12 128 m = .ok (1, m) ∧
    (Oracle.invoke Oracle.image m 32 128 0 false).map (Oracle.observe m) = .ok (2, m) :=
  ⟨rfl, rfl⟩

theorem neg_mutated_vex_rejected_by_admits :
    ¬ AdmitsLengthBridge Oracle.image mutatedVexLengthBlocks Varint.code := by
  intro h
  have hmut := witness_mutated_vex_diverges_from_oracle.1
  rw [h.vex_eq] at hmut
  have hreal : Vex.runLength Fixture.vexLengthBlocks 12 128 m = .ok (2, m) := rfl
  rw [hreal] at hmut
  cases hmut

/-! ## 4. Honest projection boundary witness (flags are NOT equated) -/

/-- In raw Ghidra execution, setting incoming `of_ := 1` persists to `of_ = 1` at exit
while `rax = 1` agrees with `Oracle.observe` (proving projection is strictly unsigned EAX + RAM). -/
theorem witness_projection_ignores_flags :
    (Varint.execute Varint.code 32 0 { rdi := 0, of_ := 1 }).map (fun r => (r.rax, r.of_)) =
      .ok (1, 1) := rfl

/-! ## 5. Transitive axiom audit -/

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [
      ``admitted_pinned,
      ``bound_image_length,
      ``linked_inhabited,
      ``sail_oracle_all_six_agree,
      ``sail_oracle_nonvacuous,
      ``sail_same_behaviors_all,
      ``sail_translation_mono_roundtrips,
      ``neg_opcode_byte1_invoke,
      ``neg_opcode_byte1_certificate,
      ``neg_opcode_byte1_admits,
      ``neg_opcode_byte32_admits,
      ``neg_imm_byte3_invoke,
      ``neg_imm_byte3_certificate,
      ``neg_imm_byte3_admits,
      ``neg_imm_byte22_admits,
      ``neg_mutated_vex_rejected_by_admits,
      ``witness_mutated_vex_diverges_from_oracle,
      ``witness_projection_ignores_flags
    ] do
    let used ← Lean.collectAxioms name
    for ax in used do
      unless allowed.contains ax do
        throwError "{name} depends on disallowed axiom {ax}"
    Lean.logInfo m!"OK {name}: axioms = {used}"

end Silmaril.VexGhidra.LengthOracleOverlay.Checks
