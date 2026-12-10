module

public import Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraCodecSim

/-!
# Isolated Sail Codec Oracle Overlay (`sqlite3PutVarint` / `sqlite3GetVarint` short paths)

Connects the pinned REMS Sail x86-64 short-codec oracle (`Silmaril.Machine.Ghidra.Varint.CodecOracle`,
pinned to #10193 @ `f006cef5449e872c28e5f3961374860f52446f61`) to all six concrete short-codec
artifacts of the VEX ↔ Ghidra bridge:
1. Raw Ghidra lift (`Codec.code`, 194 instructions)
2. Raw LibVEX lift (`Fixture.vexCodecShortBlocks`, 9 real short-codec blocks)
3. Translated `G → V` (`ghidraCodecToVex Codec.code`, 194 VEX blocks)
4. Translated `V → G` (`vexToGhidraCodecPackets Fixture.vexCodecShortBlocks`, 9 packets / 13 instrs)
5. Packet round trip `V → G → V` (9 VEX blocks, exact `IMark`s preserved)
6. Packet round trip `G → V → G` (194 packets / 194 instrs, exact `IMark`s preserved)

**Honest projection & trust boundary**:
- Observation at the Sail short-codec boundary is the exact whole reply `(n : UInt64, t : Codec.State)`
  at `CodecOracle.layout = ⟨16, 32, 72⟩`, where `n` is the returned byte count (`1` or `2`),
  `t.bytes` tracks every RAM byte and initialization bit, and `t.events` records every ordinary
  buffer/result load and store in retirement order.
- Scope is explicitly restricted to the pinned short-codec domain (`CodecOracle.Backing s` and
  `CodecOracle.Input c s`: `put x` for `x < 16384`, and 1-byte / 2-byte `get` including
  noncanonical `0x80 0x00`). Multi-byte helper paths (`x ≥ 16384` or 3..9-byte `get`),
  non-oracle layouts, and fault outcomes are outside this Sail comparison.
- Every byte of the 784-byte `codec.hex` image is bound via `CodecOracle.hexBytes` and
  `AdmitsCodecBridge`; any single-byte mutation (including unused tail bytes outside reached
  windows) is rejected by `CodecOracle.invokeOn` and `AdmitsCodecBridge`.
- The external Sail-to-snapshot extraction boundary remains that documented in
  `tools/ghidra-varint/codec-oracle/README.md`.
-/

public section

namespace Silmaril.VexGhidra.CodecOracleOverlay

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.CodecOracle
open Silmaril.Machine.Ghidra.Varint.Monotonicity
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Codec (State Layout)
open Short (Call)

/-- Exact 784-byte code binding and kernel-checked bridge admission for the short codec.
Untrusted candidate bytes and lifted IRs are only admitted when the 784 bytes match the
independently parsed `codec.hex` image and all four bidirectional bridge translations
succeed with exact `IMark` preservation. -/
structure AdmitsCodecBridge (code : List Nat) (vexProg : List Vex.Raw.Block)
    (ghidraProg : List Codec.Instr)
    (gVex : List Vex.Raw.Block) (vGhidra : List CodecBlockPacket)
    (vgv : List Vex.Raw.Block) (gvg : List CodecBlockPacket) : Prop where
  bytes_eq : CodecOracle.hexBytes CodecOracle.hexText.toList = some code
  vex_eq : vexProg = Fixture.vexCodecShortBlocks
  ghidra_eq : ghidraProg = Codec.code
  gv_ok : ghidraCodecToVex ghidraProg = .ok gVex
  vg_ok : vexToGhidraCodecPackets vexProg = .ok vGhidra
  vgv_ok : ghidraCodecPacketsToVex vGhidra = .ok vgv
  gvg_ok : vexToGhidraCodecPackets gVex = .ok gvg
  vgv_marks : vgv.map extractBlockMarks = vexProg.map extractBlockMarks
  gvg_marks : gvg.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
    ghidraProg.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none))

/-- The pinned 784-byte `CodecOracle.image`, real 9-block LibVEX short-codec lift
(`Fixture.vexCodecShortBlocks`), and 194-instruction Ghidra lift (`Codec.code`) satisfy
`AdmitsCodecBridge`, discharged in the Lean kernel with zero execution premises. -/
theorem admitted_pinned :
    ∃ gVex vGhidra vgv gvg,
      AdmitsCodecBridge CodecOracle.image Fixture.vexCodecShortBlocks Codec.code
        gVex vGhidra vgv gvg := by
  obtain ⟨gVex, vGhidra, vgv, gvg, hgv, hvg, hvgv, hgvg, hvgvM, hgvgM, _, _⟩ :=
    codec_short_all_six_agree
  refine ⟨gVex, vGhidra, vgv, gvg, ?_⟩
  exact {
    bytes_eq := CodecOracle.image_eq ▸ CodecOracle.parsed_fixture
    vex_eq := rfl
    ghidra_eq := rfl
    gv_ok := hgv
    vg_ok := hvg
    vgv_ok := hvgv
    gvg_ok := hgvg
    vgv_marks := hvgvM
    gvg_marks := hgvgM
  }

/-- Any admitted code image has exact length 784 bytes. -/
theorem bound_image_length {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (h : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg) :
    code.length = 784 := by
  have hcode : code = CodecOracle.image :=
    (Option.some.inj (h.bytes_eq.symm.trans CodecOracle.parsed_fixture)).trans
      CodecOracle.image_eq.symm
  rw [hcode]
  exact CodecOracle.bounds.1

/-- `CodecOracle.Input .get s` implies `Short.shortInput s CodecOracle.layout`. -/
theorem input_get_shortInput {s : State} (hb : Backing s) (hg : Input .get s) :
    Short.shortInput s CodecOracle.layout := by
  intro a' b' ha' hb'
  cases hg with
  | one a hfirst hlo =>
    have hba : Short.byteAt? s CodecOracle.layout.buffer = some a := by
      unfold Short.byteAt?
      simp [CodecOracle.layout, hb.1, hfirst]
    rw [hba] at ha'; cases ha'
    exact Or.inl hlo
  | two a b hfirst hhi hsecond hlo =>
    have hbb : Short.byteAt? s (CodecOracle.layout.buffer + 1) = some b := by
      unfold Short.byteAt?
      simp [CodecOracle.layout, hb.1, hsecond]
    rw [hbb] at hb'; cases hb'
    exact Or.inr hlo

/-- Helper: `CodecOracle.layout` is valid. -/
theorem layout_valid : CodecOracle.layout.valid = true := by decide

/-- Helper: for any `Backing s` and `Input c s`, `CodecOracle.invoke c s = some (n, t)`
agrees with `Short.putSpec` / `Short.getSpec`. -/
theorem retirement_spec {c : Call} {s : State} (hb : Backing s) (hc : Input c s) :
    ∃ n t, CodecOracle.invoke c s = some (n, t) ∧ Backing t ∧ Input .get t ∧
      (match c with
       | .put x => Short.putSpec x s CodecOracle.layout = .ok (n, t)
       | .get => Short.getSpec s CodecOracle.layout = .ok (n, t)
       | .length _ => False) := by
  obtain ⟨n, t, hinv, hbt, hgt, hfin⟩ := CodecOracle.retirement hb hc
  refine ⟨n, t, hinv, hbt, hgt, ?_⟩
  cases hc with
  | put hx =>
    dsimp only
    have h1 := (hfin Codec.budget (show 12 ≤ Codec.budget by decide)).1
    rw [Codec.invokeChecked_code] at h1
    rw [← Short.put_eq _ s CodecOracle.layout hx]
    exact h1
  | one a hfirst hlo =>
    dsimp only
    have h1 := (hfin Codec.budget (show 16 ≤ Codec.budget by decide)).1
    rw [Codec.invokeChecked_code] at h1
    rw [← Short.get_eq s CodecOracle.layout (input_get_shortInput hb (.one a hfirst hlo))]
    exact h1
  | two a b hfirst hhi hsecond hlo =>
    dsimp only
    have h1 := (hfin Codec.budget (show 16 ≤ Codec.budget by decide)).1
    rw [Codec.invokeChecked_code] at h1
    rw [← Short.get_eq s CodecOracle.layout (input_get_shortInput hb (.two a b hfirst hhi hsecond hlo))]
    exact h1

/-- End-to-end Sail short-codec oracle soundness for ALL six concrete codec bridge artifacts
over every backed caller state `s` and every short `put` (`x < 16384`) or short `get`
(1-byte or 2-byte, including noncanonical `0x80 0x00`), with zero execution or agreement
premises. -/
theorem sail_codec_all_six_agree
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg)
    {c : Call} {s : State} (hb : Backing s) (hc : Input c s) :
    ∃ n t, CodecOracle.invokeOn code c s = some (n, t) ∧ Backing t ∧ Input .get t ∧
      match c with
      | .put x =>
        Codec.invoke gp .put CodecOracle.layout x s Codec.budget = .ok (n, t) ∧
        Vex.invokeCodec vp .put CodecOracle.layout x s vexCodecShortBudget = .ok (n, t) ∧
        Vex.invokeCodec gVex .put CodecOracle.layout x s Codec.budget = .ok (n, t) ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .put CodecOracle.layout x s (vexCodecShortBudget + 1) = .ok (n, t) ∧
        Vex.invokeCodec vgv .put CodecOracle.layout x s (vexCodecShortBudget + 1) = .ok (n, t) ∧
        Codec.invoke (codecPacketsToInstrs gvg) .put CodecOracle.layout x s (Codec.budget + 1) = .ok (n, t)
      | .get =>
        Codec.invoke gp .get CodecOracle.layout 0 s Codec.budget = .ok (n, t) ∧
        Vex.invokeCodec vp .get CodecOracle.layout 0 s vexCodecShortBudget = .ok (n, t) ∧
        Vex.invokeCodec gVex .get CodecOracle.layout 0 s Codec.budget = .ok (n, t) ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .get CodecOracle.layout 0 s (vexCodecShortBudget + 1) = .ok (n, t) ∧
        Vex.invokeCodec vgv .get CodecOracle.layout 0 s (vexCodecShortBudget + 1) = .ok (n, t) ∧
        Codec.invoke (codecPacketsToInstrs gvg) .get CodecOracle.layout 0 s (Codec.budget + 1) = .ok (n, t)
      | .length _ => False := by
  have hcode : code = CodecOracle.image :=
    (Option.some.inj (hadm.bytes_eq.symm.trans CodecOracle.parsed_fixture)).trans
      CodecOracle.image_eq.symm
  rw [hcode, hadm.vex_eq, hadm.ghidra_eq]
  obtain ⟨gVex', vGhidra', vgv', gvg', hgv', hvg', hvgv', hgvg', _, _, hputAll, hgetAll⟩ :=
    codec_short_all_six_agree
  have hgVexEq : gVex = gVex' :=
    Except.ok.inj ((hadm.ghidra_eq ▸ hadm.gv_ok).symm.trans hgv')
  have hvGhidraEq : vGhidra = vGhidra' :=
    Except.ok.inj ((hadm.vex_eq ▸ hadm.vg_ok).symm.trans hvg')
  have hvgvEq : vgv = vgv' :=
    Except.ok.inj ((hvGhidraEq ▸ hadm.vgv_ok).symm.trans hvgv')
  have hgvgEq : gvg = gvg' :=
    Except.ok.inj ((hgVexEq ▸ hadm.gvg_ok).symm.trans hgvg')
  subst hgVexEq; subst hvGhidraEq; subst hvgvEq; subst hgvgEq
  obtain ⟨n, t, hinv, hbt, hgt, hspec⟩ := retirement_spec hb hc
  refine ⟨n, t, hinv, hbt, hgt, ?_⟩
  cases hc with
  | put hx => exact hputAll _ s t CodecOracle.layout n hx hspec
  | one a hfirst hlo =>
    exact hgetAll s t CodecOracle.layout n (input_get_shortInput hb (.one a hfirst hlo)) hspec
  | two a b hfirst hhi hsecond hlo =>
    exact hgetAll s t CodecOracle.layout n (input_get_shortInput hb (.two a b hfirst hhi hsecond hlo)) hspec

/-! ## Multi-call program equivalence & refinement monotonicity against `CodecOracle.oracle` -/

/-- Scoped successful-outcome machine for any VEX block program at `CodecOracle.layout`. -/
@[expose] def vexMachine (bs : List Vex.Raw.Block) (fuel : Nat) : Machine Call :=
  fun c s l h =>
    l = CodecOracle.layout ∧ Backing s ∧ Input c s ∧
    match c with
    | .put x => ∃ r, Vex.invokeCodec bs .put l x s fuel = .ok r ∧ h = .ok r
    | .get => ∃ r, Vex.invokeCodec bs .get l 0 s fuel = .ok r ∧ h = .ok r
    | .length _ => False

/-- Scoped successful-outcome machine for any Ghidra codec instruction list at `CodecOracle.layout`. -/
@[expose] def ghidraMachine (prog : List Codec.Instr) (fuel : Nat) : Machine Call :=
  fun c s l h =>
    l = CodecOracle.layout ∧ Backing s ∧ Input c s ∧
    match c with
    | .put x => ∃ r, Codec.invoke prog .put l x s fuel = .ok r ∧ h = .ok r
    | .get => ∃ r, Codec.invoke prog .get l 0 s fuel = .ok r ∧ h = .ok r
    | .length _ => False

/-- Single-call equivalence between `CodecOracle.oracle` and all five VEX / translated /
round-trip machines on the pinned short-codec domain. -/
theorem sail_codec_call_iff
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg)
    {c : Call} {s : State} (hb : Backing s) (hc : Input c s) (l : Layout) (r : Reply) :
    (CodecOracle.oracle c s l r ↔ vexMachine vp vexCodecShortBudget c s l r) ∧
    (CodecOracle.oracle c s l r ↔ vexMachine gVex Codec.budget c s l r) ∧
    (CodecOracle.oracle c s l r ↔ ghidraMachine (codecPacketsToInstrs vGhidra) (vexCodecShortBudget + 1) c s l r) ∧
    (CodecOracle.oracle c s l r ↔ vexMachine vgv (vexCodecShortBudget + 1) c s l r) ∧
    (CodecOracle.oracle c s l r ↔ ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1) c s l r) := by
  have hcode : code = CodecOracle.image :=
    (Option.some.inj (hadm.bytes_eq.symm.trans CodecOracle.parsed_fixture)).trans
      CodecOracle.image_eq.symm
  obtain ⟨n, t, hinv, _, _, hall⟩ := sail_codec_all_six_agree hadm hb hc
  rw [hcode] at hinv
  have hinv' : CodecOracle.invoke c s = some (n, t) := hinv
  cases hc with
  | put hx =>
    rcases hall with ⟨_, hv, hgv, hvg, hvgv, hgvg⟩
    unfold CodecOracle.oracle vexMachine ghidraMachine
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · constructor
        · rintro ⟨rfl, r', hr', rfl⟩
          rw [hinv'] at hr'; cases hr'
          exact ⟨rfl, hb, .put hx, (n, t), by assumption, rfl⟩
        · rintro ⟨rfl, _, _, r', hr', rfl⟩
          simp only [hv, hgv, hvg, hvgv, hgvg, Except.ok.injEq] at hr'
          subst hr'
          exact ⟨rfl, (n, t), hinv', rfl⟩
  | one a hfirst hlo =>
    rcases hall with ⟨_, hv, hgv, hvg, hvgv, hgvg⟩
    unfold CodecOracle.oracle vexMachine ghidraMachine
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · constructor
        · rintro ⟨rfl, r', hr', rfl⟩
          rw [hinv'] at hr'; cases hr'
          exact ⟨rfl, hb, .one a hfirst hlo, (n, t), by assumption, rfl⟩
        · rintro ⟨rfl, _, _, r', hr', rfl⟩
          simp only [hv, hgv, hvg, hvgv, hgvg, Except.ok.injEq] at hr'
          subst hr'
          exact ⟨rfl, (n, t), hinv', rfl⟩
  | two a b hfirst hhi hsecond hlo =>
    rcases hall with ⟨_, hv, hgv, hvg, hvgv, hgvg⟩
    unfold CodecOracle.oracle vexMachine ghidraMachine
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · constructor
        · rintro ⟨rfl, r', hr', rfl⟩
          rw [hinv'] at hr'; cases hr'
          exact ⟨rfl, hb, .two a b hfirst hhi hsecond hlo, (n, t), by assumption, rfl⟩
        · rintro ⟨rfl, _, _, r', hr', rfl⟩
          simp only [hv, hgv, hvg, hvgv, hgvg, Except.ok.injEq] at hr'
          subst hr'
          exact ⟨rfl, (n, t), hinv', rfl⟩

/-- Transport `runs` across any machine that agrees with `CodecOracle.oracle` on every
scoped call. -/
theorem runs_eq_oracle_of_call_iff {m : Machine Call}
    (hcall : ∀ c s, Backing s → Input c s → ∀ r, CodecOracle.oracle c s CodecOracle.layout r ↔
      m c s CodecOracle.layout r) :
    ∀ (p : Program Call) (s : State), Scoped p s → ∀ y,
      runs m p s CodecOracle.layout y ↔ runs CodecOracle.oracle p s CodecOracle.layout y
  | .skip, _, _, _ => Iff.rfl
  | .call c, s, ⟨hb, hc⟩, y => by
    unfold runs
    constructor
    · rintro ⟨h, hm, rfl⟩; exact ⟨h, (hcall c s hb hc h).mpr hm, rfl⟩
    · rintro ⟨h, ho, rfl⟩; exact ⟨h, (hcall c s hb hc h).mp ho, rfl⟩
  | .choice p q, s, ⟨hp, hq⟩, y =>
    or_congr (runs_eq_oracle_of_call_iff hcall p s hp y)
      (runs_eq_oracle_of_call_iff hcall q s hq y)
  | .seq p q, s, ⟨hp, hq⟩, y => by
    unfold runs sequence
    constructor
    · rintro ⟨h, hrun, hrest⟩
      have hor : runs CodecOracle.oracle p s CodecOracle.layout h :=
        (runs_eq_oracle_of_call_iff hcall p s hp h).mp hrun
      refine ⟨h, hor, ?_⟩
      cases h with
      | error e => exact hrest
      | ok nt =>
        rcases nt with ⟨ns, t⟩
        rcases hrest with ⟨k, hk, rfl⟩
        have hspec : spec p s CodecOracle.layout (.ok (ns, t)) :=
          (translated_iff (CodecOracle.admitted hp) _).mp ((CodecOracle.runs_iff hp _).mp hor)
        exact ⟨k, (runs_eq_oracle_of_call_iff hcall q t (hq ns t hspec) k).mp hk, rfl⟩
    · rintro ⟨h, hor, hrest⟩
      have hrun : runs m p s CodecOracle.layout h :=
        (runs_eq_oracle_of_call_iff hcall p s hp h).mpr hor
      refine ⟨h, hrun, ?_⟩
      cases h with
      | error e => exact hrest
      | ok nt =>
        rcases nt with ⟨ns, t⟩
        rcases hrest with ⟨k, hk, rfl⟩
        have hspec : spec p s CodecOracle.layout (.ok (ns, t)) :=
          (translated_iff (CodecOracle.admitted hp) _).mp ((CodecOracle.runs_iff hp _).mp hor)
        exact ⟨k, (runs_eq_oracle_of_call_iff hcall q t (hq ns t hspec) k).mpr hk, rfl⟩

/-- Multi-call program equivalence: on every `Scoped p s`, all five VEX / translated /
round-trip machines have the exact same `runs` relation as `CodecOracle.oracle`. -/
theorem sail_codec_runs_iff_all
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg)
    {p : Program Call} {s : State} (hs : Scoped p s) (y : Outcome) :
    (runs (vexMachine vp vexCodecShortBudget) p s CodecOracle.layout y ↔
      runs CodecOracle.oracle p s CodecOracle.layout y) ∧
    (runs (vexMachine gVex Codec.budget) p s CodecOracle.layout y ↔
      runs CodecOracle.oracle p s CodecOracle.layout y) ∧
    (runs (ghidraMachine (codecPacketsToInstrs vGhidra) (vexCodecShortBudget + 1)) p s CodecOracle.layout y ↔
      runs CodecOracle.oracle p s CodecOracle.layout y) ∧
    (runs (vexMachine vgv (vexCodecShortBudget + 1)) p s CodecOracle.layout y ↔
      runs CodecOracle.oracle p s CodecOracle.layout y) ∧
    (runs (ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1)) p s CodecOracle.layout y ↔
      runs CodecOracle.oracle p s CodecOracle.layout y) :=
  ⟨runs_eq_oracle_of_call_iff (fun _ _ hb hc r => (sail_codec_call_iff hadm hb hc _ r).1) p s hs y,
   runs_eq_oracle_of_call_iff (fun _ _ hb hc r => (sail_codec_call_iff hadm hb hc _ r).2.1) p s hs y,
   runs_eq_oracle_of_call_iff (fun _ _ hb hc r => (sail_codec_call_iff hadm hb hc _ r).2.2.1) p s hs y,
   runs_eq_oracle_of_call_iff (fun _ _ hb hc r => (sail_codec_call_iff hadm hb hc _ r).2.2.2.1) p s hs y,
   runs_eq_oracle_of_call_iff (fun _ _ hb hc r => (sail_codec_call_iff hadm hb hc _ r).2.2.2.2) p s hs y⟩

/-- Refinement monotonicity on the inhabited common domain `CodecOracle.ready`
(`CodecOracle.ready_inhabited : ready witness layout`): both round-trip machines
(`V → G → V` and `G → V → G`) preserve and reflect relative refinement against
`CodecOracle.oracle`. -/
theorem sail_codec_short_order_roundtrips
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg)
    {p q : Program Call} (hp : ShortProgram p) (hq : ShortProgram q) :
    (RefinesOn ready (runs (vexMachine vgv (vexCodecShortBudget + 1)) p)
                     (runs (vexMachine vgv (vexCodecShortBudget + 1)) q) ↔
     RefinesOn ready (runs CodecOracle.oracle p) (runs CodecOracle.oracle q)) ∧
    (RefinesOn ready (runs (ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1)) p)
                     (runs (ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1)) q) ↔
     RefinesOn ready (runs CodecOracle.oracle p) (runs CodecOracle.oracle q)) := by
  constructor
  · unfold RefinesOn
    refine forall_congr' fun s => forall_congr' fun l => imp_congr_right fun h => ?_
    rcases h with ⟨rfl, hb, hget⟩
    have hsp := CodecOracle.ready_scoped hp ⟨rfl, hb, hget⟩
    have hsq := CodecOracle.ready_scoped hq ⟨rfl, hb, hget⟩
    refine forall_congr' fun y => ?_
    rw [(sail_codec_runs_iff_all hadm hsp y).2.2.2.1, (sail_codec_runs_iff_all hadm hsq y).2.2.2.1]
  · unfold RefinesOn
    refine forall_congr' fun s => forall_congr' fun l => imp_congr_right fun h => ?_
    rcases h with ⟨rfl, hb, hget⟩
    have hsp := CodecOracle.ready_scoped hp ⟨rfl, hb, hget⟩
    have hsq := CodecOracle.ready_scoped hq ⟨rfl, hb, hget⟩
    refine forall_congr' fun y => ?_
    rw [(sail_codec_runs_iff_all hadm hsp y).2.2.2.2, (sail_codec_runs_iff_all hadm hsq y).2.2.2.2]

/-- End-to-end `put x; get` round-trip witness on both `V → G → V` and `G → V → G`
against `CodecOracle.roundtrip`: recovers `x` in the result event and all 8 bytes. -/
theorem sail_codec_put_get_roundtrip
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg)
    (x : UInt64) (hx : x.toNat < 16384) (s : State) (hb : Backing s) :
    ∃ u,
      (∀ y, runs (vexMachine vgv (vexCodecShortBudget + 1)) (pair x) s CodecOracle.layout y ↔
        y = .ok ([measured x, measured x], u)) ∧
      (∀ y, runs (ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1)) (pair x) s CodecOracle.layout y ↔
        y = .ok ([measured x, measured x], u)) ∧
      u.events.back? = some ⟨.store, .result, 32, 8, x.toNat⟩ ∧
      ∀ i, i < 8 → Short.byteAt? u (32 + i) = some (x.toNat / 256^i).toUInt8 := by
  obtain ⟨u, hpair, hev, hbytes⟩ := CodecOracle.roundtrip x hx s hb
  have hsc : Scoped (pair x) s := CodecOracle.put_first hx (by trivial : ShortProgram (.call .get)) hb
  refine ⟨u, ?_, ?_, hev, hbytes⟩
  · intro y; rw [(sail_codec_runs_iff_all hadm hsc y).2.2.2.1]; exact hpair y
  · intro y; rw [(sail_codec_runs_iff_all hadm hsc y).2.2.2.2]; exact hpair y

/-- Strict refinement non-triviality witness on both round-trip machines (reusing
`CodecOracle.strict_pair` on the inhabited `ready` domain). -/
theorem sail_codec_strict_pair_roundtrips
    {code : List Nat} {vp : List Vex.Raw.Block} {gp : List Codec.Instr}
    {gVex : List Vex.Raw.Block} {vGhidra : List CodecBlockPacket}
    {vgv : List Vex.Raw.Block} {gvg : List CodecBlockPacket}
    (hadm : AdmitsCodecBridge code vp gp gVex vGhidra vgv gvg) :
    let mVgv := vexMachine vgv (vexCodecShortBudget + 1)
    let mGvg := ghidraMachine (codecPacketsToInstrs gvg) (Codec.budget + 1)
    (RefinesOn ready (runs mVgv (pair 128)) (runs mVgv (.choice (pair 128) (pair 129))) ∧
     ¬ RefinesOn ready (runs mVgv (.choice (pair 128) (pair 129))) (runs mVgv (pair 128))) ∧
    (RefinesOn ready (runs mGvg (pair 128)) (runs mGvg (.choice (pair 128) (pair 129))) ∧
     ¬ RefinesOn ready (runs mGvg (.choice (pair 128) (pair 129))) (runs mGvg (pair 128))) := by
  have hp1 : ShortProgram (pair 128) := ⟨show (128 : UInt64).toNat < 16384 by decide, trivial⟩
  have hp2 : ShortProgram (.choice (pair 128) (pair 129)) :=
    ⟨⟨show (128 : UInt64).toNat < 16384 by decide, trivial⟩,
     ⟨show (129 : UInt64).toNat < 16384 by decide, trivial⟩⟩
  have hord12 := sail_codec_short_order_roundtrips hadm hp1 hp2
  have hord21 := sail_codec_short_order_roundtrips hadm hp2 hp1
  have hst := CodecOracle.strict_pair
  exact ⟨⟨hord12.1.mpr hst.1, fun h => hst.2 (hord21.1.mp h)⟩,
         ⟨hord12.2.mpr hst.1, fun h => hst.2 (hord21.2.mp h)⟩⟩

end Silmaril.VexGhidra.CodecOracleOverlay
