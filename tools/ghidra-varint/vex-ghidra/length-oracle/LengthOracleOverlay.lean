module

public import Silmaril.Machine.Ghidra.Oracle.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLengthSim

/-!
# Isolated Sail Length Oracle Overlay (`sqlite3VarintLen`)

Connects the pinned REMS Sail x86-64 oracle (`Silmaril.Machine.Ghidra.Oracle`,
pinned to #10169 @ `00195814bdfff9f1a8f26ff3f0f8c2b38d97e7a4`, tree
`f29c34213b0854b7ac6687a10fec6d0e880af420`) to all six concrete `sqlite3VarintLen`
artifacts of the VEX ↔ Ghidra bridge:
1. Raw LibVEX lift (`Fixture.vexLengthBlocks`)
2. Raw Ghidra lift (`Varint.code`)
3. Translated `V → G` (`vexLengthFixtureAsGhidra`)
4. Translated `G → V` (`ghidraLengthFixtureAsVex`)
5. Packet round trip `V → G → V` (`lengthRoundTripVGV`, exact `IMark`s preserved)
6. Packet round trip `G → V → G` (`lengthRoundTripGVG`, exact `IMark`s preserved)

**Honest projection & trust boundary**:
- Observation is strictly `Oracle.observe mem t = ((t.ax % 2^32).toUInt64, mem)`:
  unsigned 32-bit `EAX` and unchanged caller data map `mem`.
- No flag (`CF`/`PF`/`ZF`/`SF`/`OF`), stack-pointer (`RSP`), or return-address
  (`RIP`) equivalence is claimed across the VEX/Ghidra/Sail models.
- The 33-byte code image (`Oracle.lengthBytes`) is kernel-checked via
  `Oracle.Certificate` and `AdmitsLengthBridge`; any single-byte mutation is rejected.
- The external Sail-to-table extraction boundary remains that documented in
  `tools/ghidra-varint/oracle/TRUST.md`.
-/

public section

namespace Silmaril.VexGhidra.LengthOracleOverlay

open Silmaril.Machine.Ghidra
open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

/-- Exact 33-byte code binding and kernel-checked bridge admission for `sqlite3VarintLen`.
Untrusted candidate bytes and lifted IRs are only admitted when they match the pinned
33-byte Sail oracle image and pass all four bidirectional bridge translations with exact
`IMark` preservation. -/
structure AdmitsLengthBridge (bytes : List UInt8) (vexProg : List Vex.Raw.Block)
    (ghidraProg : List Varint.Instr) : Prop where
  bytes_eq : bytes = Oracle.lengthBytes
  vex_eq : vexProg = Fixture.vexLengthBlocks
  ghidra_eq : ghidraProg = Varint.code
  vg_ok : vexToGhidraLengthPackets vexProg = .ok vexLengthFixtureAsPackets
  gv_ok : ghidraLengthToVex ghidraProg = .ok ghidraLengthFixtureAsVex
  vgv_ok : ghidraLengthPacketsToVex vexLengthFixtureAsPackets = .ok lengthRoundTripVGV
  gvg_ok : vexToGhidraLengthPackets ghidraLengthFixtureAsVex = .ok lengthRoundTripGVGPackets
  vgv_marks : lengthRoundTripVGV.map extractBlockMarks = vexProg.map extractBlockMarks
  gvg_marks : lengthRoundTripGVGPackets.map (·.bodyMarks) = ghidraProg.map (fun i => [⟨i.pc, i.size⟩])

/-- The pinned 33-byte oracle image (`Oracle.image`), real LibVEX lift
(`Fixture.vexLengthBlocks`), and real Ghidra lift (`Varint.code`) satisfy
`AdmitsLengthBridge`, discharged purely in the Lean kernel. -/
theorem admitted_pinned :
    AdmitsLengthBridge Oracle.image Fixture.vexLengthBlocks Varint.code :=
  { bytes_eq := Oracle.certified.imageEq
    vex_eq := rfl
    ghidra_eq := rfl
    vg_ok := vexLengthFixture_to_packets_ok
    gv_ok := ghidraLengthFixture_to_vex_ok
    vgv_ok := lengthRoundTrip_VGV_ok
    gvg_ok := lengthRoundTrip_GVG_ok
    vgv_marks := lengthRoundTrip_VGV_exact_marks
    gvg_marks := lengthRoundTrip_GVG_exact_marks }

/-- Exact 33-byte length of the bound oracle image. -/
theorem bound_image_length {bytes : List UInt8} {vp : List Vex.Raw.Block} {gp : List Varint.Instr}
    (h : AdmitsLengthBridge bytes vp gp) : bytes.length = 33 := by
  rw [h.bytes_eq]; rfl

/-- Inhabited caller-linkage witness reused directly from `Oracle.linked_exists`. -/
theorem linked_inhabited : ∃ m, Oracle.Linked m 0x1234 :=
  Oracle.linked_exists

/-- End-to-end Sail oracle soundness for ALL six `sqlite3VarintLen` artifacts over ALL
`x, ax : UInt64`, `zf : Bool`, any linked caller memory `mem`, and sufficient fuel.
No execution or agreement premise is assumed. -/
theorem sail_oracle_all_six_agree
    {bytes : List UInt8} {vp : List Vex.Raw.Block} {gp : List Varint.Instr}
    (hadm : AdmitsLengthBridge bytes vp gp)
    (mem : Oracle.Memory) (target fuel : Nat)
    (hlink : Oracle.Linked mem target) (hfuel : 32 ≤ fuel)
    (x ax : UInt64) (zf : Bool) :
    ∃ t, Oracle.invoke bytes mem fuel x ax zf = .ok t ∧
      Vex.runLength vp vexLengthBudget x mem = .ok (Oracle.observe mem t) ∧
      Varint.runLength x mem = .ok (Oracle.observe mem t) ∧
      runGhidraLength vexLengthFixtureAsGhidra (vexLengthBudget + 1) x mem = .ok (Oracle.observe mem t) ∧
      Vex.runLength ghidraLengthFixtureAsVex budget x mem = .ok (Oracle.observe mem t) ∧
      Vex.runLength lengthRoundTripVGV (vexLengthBudget + 1) x mem = .ok (Oracle.observe mem t) ∧
      runGhidraLength lengthRoundTripGVG (budget + 1) x mem = .ok (Oracle.observe mem t) := by
  have hbytes : bytes = Oracle.image := hadm.bytes_eq.trans Oracle.certified.imageEq.symm
  rw [hbytes, hadm.vex_eq]
  obtain ⟨t, hinv, hgh⟩ := Oracle.sound mem target fuel hlink hfuel x ax zf
  have h6 := length_bidirectional_all_agree x mem
  have hobs : Oracle.observe mem t = (measured x, mem) := by
    have hEq := hgh.symm.trans h6.2.1
    exact Except.ok.inj hEq
  refine ⟨t, hinv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hobs]; exact h6.1
  · exact hgh
  · rw [hobs]; exact h6.2.2.1
  · rw [hobs]; exact h6.2.2.2.1
  · rw [hobs]; exact h6.2.2.2.2.1
  · rw [hobs]; exact h6.2.2.2.2.2

/-- Non-vacuous specialization at an inhabited caller memory `m` with `Oracle.Linked m 0x1234`. -/
theorem sail_oracle_nonvacuous (x ax : UInt64) (zf : Bool) :
    ∃ m t, Oracle.Linked m 0x1234 ∧
      Oracle.invoke Oracle.image m 32 x ax zf = .ok t ∧
      Vex.runLength Fixture.vexLengthBlocks vexLengthBudget x m = .ok (Oracle.observe m t) ∧
      runGhidraLength vexLengthFixtureAsGhidra (vexLengthBudget + 1) x m = .ok (Oracle.observe m t) ∧
      Vex.runLength ghidraLengthFixtureAsVex budget x m = .ok (Oracle.observe m t) ∧
      Vex.runLength lengthRoundTripVGV (vexLengthBudget + 1) x m = .ok (Oracle.observe m t) ∧
      runGhidraLength lengthRoundTripGVG (budget + 1) x m = .ok (Oracle.observe m t) := by
  obtain ⟨m, hm⟩ := Oracle.linked_exists
  obtain ⟨t, hinv, h1, _, h3, h4, h5, h6⟩ :=
    sail_oracle_all_six_agree admitted_pinned m 0x1234 32 hm (Nat.le_refl _) x ax zf
  exact ⟨m, t, hm, hinv, h1, h3, h4, h5, h6⟩

/-- Behavioral target predicates for the translated and round-trip artifacts. -/
@[expose] def VexRawTarget (domain : UInt64 → Prop) (mem : Oracle.Memory) (x : UInt64)
    (y : UInt64 × Oracle.Memory) : Prop :=
  domain x ∧ Vex.runLength Fixture.vexLengthBlocks vexLengthBudget x mem = .ok y

@[expose] def VexToGhidraTarget (domain : UInt64 → Prop) (mem : Oracle.Memory) (x : UInt64)
    (y : UInt64 × Oracle.Memory) : Prop :=
  domain x ∧ runGhidraLength vexLengthFixtureAsGhidra (vexLengthBudget + 1) x mem = .ok y

@[expose] def GhidraToVexTarget (domain : UInt64 → Prop) (mem : Oracle.Memory) (x : UInt64)
    (y : UInt64 × Oracle.Memory) : Prop :=
  domain x ∧ Vex.runLength ghidraLengthFixtureAsVex budget x mem = .ok y

@[expose] def RoundTripVGVTarget (domain : UInt64 → Prop) (mem : Oracle.Memory) (x : UInt64)
    (y : UInt64 × Oracle.Memory) : Prop :=
  domain x ∧ Vex.runLength lengthRoundTripVGV (vexLengthBudget + 1) x mem = .ok y

@[expose] def RoundTripGVGTarget (domain : UInt64 → Prop) (mem : Oracle.Memory) (x : UInt64)
    (y : UInt64 × Oracle.Memory) : Prop :=
  domain x ∧ runGhidraLength lengthRoundTripGVG (budget + 1) x mem = .ok y

/-- Bidirectional behavior equivalence between the pinned Sail oracle (`Oracle.Source`)
and all five VEX / translated / round-trip targets. -/
theorem sail_same_behaviors_all (domain : UInt64 → Prop) (mem : Oracle.Memory)
    (target fuel : Nat) (hlink : Oracle.Linked mem target) (hfuel : 32 ≤ fuel)
    (ax : UInt64) (zf : Bool) (x : UInt64) (y : UInt64 × Oracle.Memory) :
    (Oracle.Source domain mem fuel ax zf x y ↔ VexRawTarget domain mem x y) ∧
    (Oracle.Source domain mem fuel ax zf x y ↔ VexToGhidraTarget domain mem x y) ∧
    (Oracle.Source domain mem fuel ax zf x y ↔ GhidraToVexTarget domain mem x y) ∧
    (Oracle.Source domain mem fuel ax zf x y ↔ RoundTripVGVTarget domain mem x y) ∧
    (Oracle.Source domain mem fuel ax zf x y ↔ RoundTripGVGTarget domain mem x y) := by
  obtain ⟨t, hinv, h1, _, h3, h4, h5, h6⟩ :=
    sail_oracle_all_six_agree admitted_pinned mem target fuel hlink hfuel x ax zf
  simp [Oracle.Source, VexRawTarget, VexToGhidraTarget, GhidraToVexTarget,
    RoundTripVGVTarget, RoundTripGVGTarget, hinv, h1, h3, h4, h5, h6]

/-- Domain monotonicity for round-trip targets against the Sail oracle. -/
theorem sail_translation_mono_roundtrips (d e : UInt64 → Prop) (sub : ∀ x, d x → e x)
    (mem : Oracle.Memory) (target fuel : Nat) (hlink : Oracle.Linked mem target)
    (hfuel : 32 ≤ fuel) (ax : UInt64) (zf : Bool) (x : UInt64) (y : UInt64 × Oracle.Memory)
    (hsrc : Oracle.Source d mem fuel ax zf x y) :
    RoundTripVGVTarget e mem x y ∧ RoundTripGVGTarget e mem x y := by
  have h := sail_same_behaviors_all d mem target fuel hlink hfuel ax zf x y
  have hvgv := h.2.2.2.1.mp hsrc
  have hgvg := h.2.2.2.2.mp hsrc
  exact ⟨⟨sub x hvgv.1, hvgv.2⟩, ⟨sub x hgvg.1, hgvg.2⟩⟩

end Silmaril.VexGhidra.LengthOracleOverlay
