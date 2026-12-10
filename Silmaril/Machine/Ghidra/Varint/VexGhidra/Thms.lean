module

public import Silmaril.Machine.Ghidra.Varint.Defs
public import Silmaril.Machine.Ghidra.Varint.Short.Thms
public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Vex
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Fixture
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateLength
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.TranslateCodec
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Defs
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexLength
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexCodec
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexLength
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLengthSim
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.GhidraToVexCodec
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraCodecSim
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.CodecGvgCheck
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.BridgeMonotonicity

/-!
# Public Verified Boundary: Bidirectional VEX ↔ Ghidra AST-to-AST Bridge

This header exports ONLY **checked whole-program theorems at named entries** for the
pinned benign SQLite x86-64 varint fixtures (`sqlite3VarintLen`, `sqlite3PutVarint`,
`sqlite3GetVarint`).

## Scope, Trust Boundary & Material Limits
1. **Verified public surface**:
   - Concrete checked whole-program successes at named entries:
     - `sqlite3VarintLen`: entry PC `0` (all `x : UInt64`, opaque caller state `σ`).
     - `sqlite3PutVarint` / `sqlite3GetVarint`: named entries `Codec.Entry.{put,helper,get}`.
   - Low-level single-block / single-packet converters (`vexBlockToGhidraLengthPacket`,
     `vexBlockToGhidraCodecPacket`, `ghidraLengthInstrToVex`, `ghidraCodecInstrToVex`,
     `ghidraLengthPacketToVex`, `ghidraCodecPacketToVex`) and `Vex.execBlock` are
     **UNCHECKED / internal** helpers, NOT standalone validated artifacts:
     - Single-block helpers do not check cross-block / self-target split-RET disjointness
       or overlapping spans, and arbitrary starting PCs in flattened output can land inside
       a split `RET`.
     - `Vex.execBlock` is an internal stepper (not a flat-IR / SSA validator) and erases
       the `RET` stack pop via the caller-return abstraction.
2. **Direction asymmetry (`V → G` vs `G → V`) & conservative packet admission**:
   - `V → G` theorems (`vexToGhidraLengthPackets`, `vexToGhidraCodecPackets`) establish
     **source-success preservation**, NOT arbitrary fault reflection or fault equivalence.
   - `G → V` theorems (`ghidraLengthToVex`, `ghidraLengthPacketsToVex`, `ghidraCodecToVex`,
     `ghidraCodecPacketsToVex`) establish both preservation and reflection of `.ok` outcomes
     at named entries.
   - Raw packet admission is sound but conservative (not total): e.g., dead `BRANCH`/`RETURN`
     fallthroughs colliding with an internal `retMark?` are conservatively rejected.
3. **Supported LibVEX codec fragment**:
   - On the LibVEX codec source side, only the **9 real short-codec blocks**
     (`Fixture.vexCodecShortBlocks`) covering `put` (`x < 16384`) and 1-byte/2-byte `get`
     (`Short.shortInput`) are recognized. Multi-byte helper paths, other flag recipes outside
     the 5 supported LibVEX lazy-flag operations (`COPY`, `SUBQ`, `LOGICB`, `LOGICL`, `SHRQ`),
     and colliding `RET` marks are unsupported and fail closed.
   - On the Ghidra codec source side (`Codec.code`, all 194 instructions), `G → V` and
     `G → V → G` succeed on all 194 instructions across all three entries (`put`, `helper`,
     `get`).
4. **Packet `IMark` placement vs raw instruction streams**:
   - `V → G → V` and `G → V → G` preserve exact variable-length x86 `MarkSpan` lists
     (`1 ≤ len ≤ 15`, contiguous, `delta = 0`, no synthetic 15-byte chunking) at
     block/packet boundaries rather than interleaving per-instruction `IMark`s between
     lowered p-code operations inside arbitrary raw instruction streams.
5. **External structural checks ≠ semantic certificates**:
   - PyVEX `IRSB.typecheck()` and C LibVEX `sanityCheckIRSB(flat=True)` validate structural
     IRSB well-formedness only; semantic correctness rests strictly on the Lean proofs below
     and the isolated Sail-x86-64 oracle overlays.
-/

public section

namespace Silmaril.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Monotonicity
open Silmaril.Machine.Ghidra.Varint.Codec (State Layout)
open Silmaril.Machine.Ghidra.Varint.Short (Call)

/-! ## 1. Length (`sqlite3VarintLen`, entry PC `0`) -/

/-- Exact kernel-checked admissions and `IMark` preservation for all four bidirectional
translations on `sqlite3VarintLen`, together with six-way agreement over ALL `x : UInt64`
and arbitrary opaque caller state `σ`. -/
theorem length_checked_all_six_agree :
    ∃ gVex vGhidra vgv gvg,
      ghidraLengthToVex code = .ok gVex ∧
      vexToGhidraLengthPackets Fixture.vexLengthBlocks = .ok vGhidra ∧
      ghidraLengthPacketsToVex vGhidra = .ok vgv ∧
      vexToGhidraLengthPackets gVex = .ok gvg ∧
      vgv.map extractBlockMarks = Fixture.vexLengthBlocks.map extractBlockMarks ∧
      gvg.map (·.bodyMarks) = code.map (fun i => [⟨i.pc, i.size⟩]) ∧
      ∀ {σ : Type} (x : UInt64) (caller : σ),
        Vex.runLength Fixture.vexLengthBlocks 12 x caller = .ok (measured x, caller) ∧
        runLength x caller = .ok (measured x, caller) ∧
        runGhidraLength (lengthPacketsToInstrs vGhidra) 13 x caller = .ok (measured x, caller) ∧
        Vex.runLength gVex budget x caller = .ok (measured x, caller) ∧
        Vex.runLength vgv 13 x caller = .ok (measured x, caller) ∧
        runGhidraLength (lengthPacketsToInstrs gvg) (budget + 1) x caller = .ok (measured x, caller) :=
  ⟨Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthFixtureAsVex,
   Proofs.Machine.Ghidra.Varint.VexGhidra.vexLengthFixtureAsPackets,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTripVGV,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTripGVGPackets,
   Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthFixture_to_vex_ok,
   Proofs.Machine.Ghidra.Varint.VexGhidra.vexLengthFixture_to_packets_ok,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTrip_VGV_ok,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTrip_GVG_ok,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTrip_VGV_exact_marks,
   Proofs.Machine.Ghidra.Varint.VexGhidra.lengthRoundTrip_GVG_exact_marks,
   fun x caller => by
     have h := Proofs.Machine.Ghidra.Varint.VexGhidra.length_bidirectional_all_agree x caller
     exact h⟩

/-- Checked whole-program `V → G` source-success preservation at length entry PC `0`
(preserves successful source VEX runs; does NOT claim arbitrary fault reflection). -/
theorem length_vexToGhidra_checked_preserves_ok {blocks : List Vex.Raw.Block}
    {pkts : List LengthBlockPacket}
    (htr : vexToGhidraLengthPackets blocks = .ok pkts)
    {σ : Type} {x : UInt64} {caller : σ} {fuelV fuelG : Nat} {res : UInt64}
    (hfuel : fuelV + 1 ≤ fuelG)
    (hv : Vex.runLength blocks fuelV x caller = .ok (res, caller)) :
    runGhidraLength (lengthPacketsToInstrs pkts) fuelG x caller = .ok (res, caller) :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.vexToGhidraLengthPackets_preserves_ok htr hfuel hv

/-- Checked whole-program raw `G → V` preservation AND reflection at length entry PC `0`. -/
theorem length_ghidraToVex_checked_iff {prog : List Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthToVex prog = .ok blocks)
    {σ : Type} {x : UInt64} {caller : σ} {fuel : Nat} {res : UInt64} :
    Vex.runLength blocks fuel x caller = .ok (res, caller) ↔
    ∃ r, execute prog fuel 0 { rdi := x.toNat } = .ok r ∧
      (r.rax % modulus 4).toUInt64 = res :=
  ⟨fun hv => let ⟨_, r, hex, hrax⟩ :=
      Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthToVex_reflects_ok htr hv
      ⟨r, hex, hrax.symm⟩,
   fun ⟨_, hex, hrax⟩ => hrax ▸ Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthToVex_preserves_ok htr caller hex⟩

/-- Checked whole-program packet `G → V` preservation at length entry PC `0`. -/
theorem length_packetsToVex_checked_preserves_ok {pkts : List LengthBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex pkts = .ok blocks)
    {σ : Type} {x : UInt64} {caller : σ} {fuel : Nat} {r : Regs}
    (hg : execute (lengthPacketsToInstrs pkts) fuel 0 { rdi := x.toNat } = .ok r) :
    Vex.runLength blocks fuel x caller = .ok ((r.rax % modulus 4).toUInt64, caller) :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthPacketsToVex_preserves_ok htr caller hg

/-- Checked whole-program packet `G → V` reflection at length entry PC `0`
(at `fuelG ≥ fuelV + 1` to account for the split `RET` step). -/
theorem length_packetsToVex_checked_reflects_ok {pkts : List LengthBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraLengthPacketsToVex pkts = .ok blocks)
    {σ : Type} {x : UInt64} {caller : σ} {fuelV fuelG : Nat} {res : UInt64}
    (hfuel : fuelV + 1 ≤ fuelG)
    (hv : Vex.runLength blocks fuelV x caller = .ok (res, caller)) :
    ∃ r, execute (lengthPacketsToInstrs pkts) fuelG 0 { rdi := x.toNat } = .ok r ∧
      (r.rax % modulus 4).toUInt64 = res :=
  let ⟨_, r, hex, hrax⟩ :=
    Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraLengthPacketsToVex_reflects_ok htr hfuel hv
  ⟨r, hex, hrax.symm⟩

/-! ## 2. Codec (`sqlite3PutVarint` / `sqlite3GetVarint`, named entries `put`/`helper`/`get`) -/

/-- Exact kernel-checked admissions, `IMark` preservation, and six-way agreement on ALL
successful short `put` (`x < 16384`) and short `get` (`Short.shortInput s l`) outcomes
across the pinned Ghidra lift (`Codec.code`, 194 instrs), the 9 real LibVEX short-codec
blocks (`Fixture.vexCodecShortBlocks`), `G → V`, `V → G`, `V → G → V`, and `G → V → G`. -/
theorem codec_checked_short_all_six_agree :
    ∃ gVex vGhidra vgv gvg,
      ghidraCodecToVex Codec.code = .ok gVex ∧
      vexToGhidraCodecPackets Fixture.vexCodecShortBlocks = .ok vGhidra ∧
      ghidraCodecPacketsToVex vGhidra = .ok vgv ∧
      vexToGhidraCodecPackets gVex = .ok gvg ∧
      vgv.map extractBlockMarks = Fixture.vexCodecShortBlocks.map extractBlockMarks ∧
      gvg.map (fun p => (p.entry, p.bodyMarks, p.retMark?)) =
        Codec.code.map (fun i => (i.pc, [⟨i.pc, i.size⟩], none)) ∧
      (∀ (x : UInt64) (s s' : State) (l : Layout) (n : UInt64),
        x.toNat < 16384 → Short.putSpec x s l = .ok (n, s') →
        Codec.runPut x s l = .ok (n, s') ∧
        Vex.invokeCodec Fixture.vexCodecShortBlocks .put l x s 4 = .ok (n, s') ∧
        Vex.invokeCodec gVex .put l x s Codec.budget = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .put l x s 5 = .ok (n, s') ∧
        Vex.invokeCodec vgv .put l x s 5 = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs gvg) .put l x s (Codec.budget + 1) = .ok (n, s')) ∧
      (∀ (s s' : State) (l : Layout) (n : UInt64),
        Short.shortInput s l → Short.getSpec s l = .ok (n, s') →
        Codec.runGet s l = .ok (n, s') ∧
        Vex.invokeCodec Fixture.vexCodecShortBlocks .get l 0 s 4 = .ok (n, s') ∧
        Vex.invokeCodec gVex .get l 0 s Codec.budget = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs vGhidra) .get l 0 s 5 = .ok (n, s') ∧
        Vex.invokeCodec vgv .get l 0 s 5 = .ok (n, s') ∧
        Codec.invoke (codecPacketsToInstrs gvg) .get l 0 s (Codec.budget + 1) = .ok (n, s')) :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.codec_short_all_six_agree

/-- Full 194-instruction `Codec.code` bidirectional `G → V` equivalence (preservation AND
reflection) across ALL three named entries (`put`, `helper`, `get`), ALL `UInt64`, ALL
layouts, ALL caller states, and ALL fuel. -/
theorem codec_full_ghidraToVex_checked_iff {bs : List Vex.Raw.Block}
    (htr : ghidraCodecToVex Codec.code = .ok bs)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State) (fuel : Nat) (ret : UInt64) :
    Vex.invokeCodec bs entry l x s0 fuel = .ok (ret, s') ↔
    Codec.invoke Codec.code entry l x s0 fuel = .ok (ret, s') :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraCodecFixture_to_vex_iff htr entry l x s0 s' fuel ret

/-- Full 194-instruction `Codec.code` `G → V → G` source-success preservation across ALL
three named entries (`put`, `helper`, `get`), ALL `UInt64`, ALL layouts, and ALL caller states. -/
theorem codec_full_roundTrip_GVG_preserves_ok {bs : List Vex.Raw.Block} {pkts : List CodecBlockPacket}
    (h1 : ghidraCodecToVex Codec.code = .ok bs)
    (h2 : vexToGhidraCodecPackets bs = .ok pkts)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State)
    (fuel fuelG : Nat) (hfg : fuel + 1 ≤ fuelG) (ret : UInt64)
    (hg : Codec.invoke Codec.code entry l x s0 fuel = .ok (ret, s')) :
    Codec.invoke (codecPacketsToInstrs pkts) entry l x s0 fuelG = .ok (ret, s') :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.codecRoundTrip_GVG_preserves_ok h1 h2 entry l x s0 s'
    fuel fuelG hfg ret hg

/-- Checked whole-program `V → G` source-success preservation at named codec entries
(preserves successful source VEX runs; does NOT claim arbitrary fault reflection). -/
theorem codec_vexToGhidra_checked_preserves_ok {blocks : List Vex.Raw.Block}
    {pkts : List CodecBlockPacket}
    (htr : vexToGhidraCodecPackets blocks = .ok pkts)
    (entry : Codec.Entry) (l : Layout) (x : UInt64) (s0 s' : State)
    (fuelV fuelG : Nat) (hfg : fuelV + 1 ≤ fuelG) (ret : UInt64)
    (hv : Vex.invokeCodec blocks entry l x s0 fuelV = .ok (ret, s')) :
    Codec.invoke (codecPacketsToInstrs pkts) entry l x s0 fuelG = .ok (ret, s') :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.vexToGhidraCodecPackets_preserves_ok htr entry l x s0 s'
    fuelV fuelG hfg ret hv

/-- Checked whole-program raw `G → V` preservation AND reflection at named codec entries. -/
theorem codec_ghidraToVex_checked_iff {prog : List Codec.Instr} {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecToVex prog = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x : UInt64} {s0 s' : State} {fuel : Nat} {ret : UInt64} :
    Vex.invokeCodec blocks entry l x s0 fuel = .ok (ret, s') ↔
    Codec.invoke prog entry l x s0 fuel = .ok (ret, s') :=
  ⟨Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraCodecToVex_reflects_ok htr,
   Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraCodecToVex_preserves_ok htr⟩

/-- Checked whole-program packet `G → V` preservation at named codec entries. -/
theorem codec_packetsToVex_checked_preserves_ok {pkts : List CodecBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecPacketsToVex pkts = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x : UInt64} {s0 s' : State} {fuel : Nat} {ret : UInt64}
    (hg : Codec.invoke (codecPacketsToInstrs pkts) entry l x s0 fuel = .ok (ret, s')) :
    Vex.invokeCodec blocks entry l x s0 fuel = .ok (ret, s') :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraCodecPacketsToVex_preserves_ok htr hg

/-- Checked whole-program packet `G → V` reflection at named codec entries
(at `fuelG ≥ fuelV + 1` to account for the split `RET` step). -/
theorem codec_packetsToVex_checked_reflects_ok {pkts : List CodecBlockPacket}
    {blocks : List Vex.Raw.Block}
    (htr : ghidraCodecPacketsToVex pkts = .ok blocks)
    {entry : Codec.Entry} {l : Layout} {x : UInt64} {s0 s' : State}
    {fuelV fuelG : Nat} {ret : UInt64} (hfg : fuelV + 1 ≤ fuelG)
    (hv : Vex.invokeCodec blocks entry l x s0 fuelV = .ok (ret, s')) :
    Codec.invoke (codecPacketsToInstrs pkts) entry l x s0 fuelG = .ok (ret, s') :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.ghidraCodecPacketsToVex_reflects_ok htr hfg hv

/-! ## 3. Monotonicity, Refinement & Composition (aligned with #10174) -/

/-- Concrete inhabited witness for `mixReady`. -/
theorem mixReady_inhabited : mixReady mixWitnessState mixWitnessLayout :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.mixReady_inhabited

/-- Unified multi-call program equivalence, refinement preservation/reflection (`RefinesOn`),
end-to-end `mix w x` round trips, and strict refinement non-triviality across all five
checked concrete bridge machines (`VexRaw`, `G → V`, `V → G`, `V → G → V`, `G → V → G`),
explicitly restricted to admitted successful calls (`SucceededOn`). -/
theorem bridge_monotonicity_refinement_and_mix :
    ∃ lenGV lenVG lenVGV lenGVG gVex vGhidra vgv gvg,
      ghidraLengthToVex code = .ok lenGV ∧
      vexToGhidraLengthPackets Fixture.vexLengthBlocks = .ok lenVG ∧
      ghidraLengthPacketsToVex lenVG = .ok lenVGV ∧
      vexToGhidraLengthPackets lenGV = .ok lenGVG ∧
      ghidraCodecToVex Codec.code = .ok gVex ∧
      vexToGhidraCodecPackets Fixture.vexCodecShortBlocks = .ok vGhidra ∧
      ghidraCodecPacketsToVex vGhidra = .ok vgv ∧
      vexToGhidraCodecPackets gVex = .ok gvg ∧
      let mVexRaw := vexBridgeMachine Fixture.vexLengthBlocks Fixture.vexCodecShortBlocks 12 4
      let mGV := vexBridgeMachine lenGV gVex budget Codec.budget
      let mVG := ghidraBridgeMachine (lengthPacketsToInstrs lenVG) (codecPacketsToInstrs vGhidra) 13 5
      let mVGV := vexBridgeMachine lenVGV vgv 13 5
      let mGVG := ghidraBridgeMachine (lengthPacketsToInstrs lenGVG) (codecPacketsToInstrs gvg)
        (budget + 1) (Codec.budget + 1)
      (∀ p s l, SucceededOn p s l → ∀ y,
        (runs mVexRaw p s l y ↔ Monotonicity.translated p s l y) ∧
        (runs mGV p s l y ↔ Monotonicity.translated p s l y) ∧
        (runs mVG p s l y ↔ Monotonicity.translated p s l y) ∧
        (runs mVGV p s l y ↔ Monotonicity.translated p s l y) ∧
        (runs mGVG p s l y ↔ Monotonicity.translated p s l y)) ∧
      (∀ d p q,
        (∀ s l, d s l → SucceededOn p s l) →
        (∀ s l, d s l → SucceededOn q s l) →
        (RefinesOn d (runs mVexRaw p) (runs mVexRaw q) ↔
          RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q)) ∧
        (RefinesOn d (runs mGV p) (runs mGV q) ↔
          RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q)) ∧
        (RefinesOn d (runs mVG p) (runs mVG q) ↔
          RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q)) ∧
        (RefinesOn d (runs mVGV p) (runs mVGV q) ↔
          RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q)) ∧
        (RefinesOn d (runs mGVG p) (runs mGVG q) ↔
          RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q))) ∧
      (∀ w x s l, x.toNat < 16384 → mixReady s l →
        ∃ t,
          (∀ y, runs mVGV (mix w x) s l y ↔ y = .ok ([measured w, measured x, measured x], t)) ∧
          (∀ y, runs mGVG (mix w x) s l y ↔ y = .ok ([measured w, measured x, measured x], t)) ∧
          t.events.back? = some ⟨.store, .result, l.result, 8, x.toNat⟩ ∧
          ∀ i, i < 8 → Short.byteAt? t (l.result + i) = some (x.toNat / 256^i).toUInt8) ∧
      (∀ w,
        (RefinesOn mixReady (runs mVGV (mix w 128)) (runs mVGV (.choice (mix w 128) (mix w 129))) ∧
         ¬ RefinesOn mixReady (runs mVGV (.choice (mix w 128) (mix w 129))) (runs mVGV (mix w 128))) ∧
        (RefinesOn mixReady (runs mGVG (mix w 128)) (runs mGVG (.choice (mix w 128) (mix w 129))) ∧
         ¬ RefinesOn mixReady (runs mGVG (.choice (mix w 128) (mix w 129))) (runs mGVG (mix w 128)))) :=
  Proofs.Machine.Ghidra.Varint.VexGhidra.bridge_all_five_monotonicity_and_mix

end Silmaril.Machine.Ghidra.Varint.VexGhidra
