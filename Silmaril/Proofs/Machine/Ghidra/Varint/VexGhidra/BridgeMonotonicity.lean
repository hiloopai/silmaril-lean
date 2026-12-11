module

public import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Defs
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraLengthSim
public import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.VexToGhidraCodecSim

/-!
# Bridge Monotonicity, Refinement & Composition (aligned with #10174)

Connects the checked concrete VEX ↔ Ghidra bridge artifacts (both `sqlite3VarintLen` and
the short `sqlite3PutVarint` / `sqlite3GetVarint` paths, including both `V → G → V` and
`G → V → G` round trips) to the `Monotonicity` program, refinement, and composition layer
from #10174 (`443583aec493c4b007de05c3883194e8f66fc667`).
-/

public section

namespace Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra

open Silmaril.Machine.Ghidra.Varint
open Silmaril.Machine.Ghidra.Varint.Monotonicity
open Silmaril.Machine.Ghidra.Varint.VexGhidra
open Silmaril.Machine.Ghidra.Varint.Codec (State Layout)
open Silmaril.Machine.Ghidra.Varint.Short (Call)

/-- Every `SucceededOn` program is `Monotonicity.Admitted`. -/
theorem succeededOn_admitted : ∀ (p : Program Call) (s : State) (l : Layout),
    SucceededOn p s l → Admitted p s l
  | .skip, _, _, _ => trivial
  | .call _, _, _, h => h.1
  | .choice p q, s, l, ⟨hp, hq⟩ =>
    ⟨succeededOn_admitted p s l hp, succeededOn_admitted q s l hq⟩
  | .seq p q, s, l, ⟨hp, hq⟩ =>
    ⟨succeededOn_admitted p s l hp,
     fun ns t hrun => succeededOn_admitted q t l (hq ns t hrun)⟩

/-- Single-call equivalence on any admitted call whose `Short.callSpec` succeeds. -/
theorem bridge_machine_call_iff_of_agree {m : Machine Call}
    (hagree : ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, m c s l h ↔ h = .ok r)
    {c : Call} {s : State} {l : Layout}
    (hsuc : SucceededOn (.call c) s l) (h : Reply) :
    m c s l h ↔ Monotonicity.requests c s l h := by
  rcases hsuc with ⟨hall, r, hspec⟩
  rw [hagree c s l r hall hspec h]
  simp [Monotonicity.requests, hspec]

/-- Multi-call program equivalence on any `SucceededOn p s l`. -/
theorem bridge_runs_iff_spec {m : Machine Call}
    (hagree : ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, m c s l h ↔ h = .ok r) :
    ∀ (p : Program Call) (s : State) (l : Layout), SucceededOn p s l → ∀ y,
      runs m p s l y ↔ Monotonicity.spec p s l y
  | .skip, _, _, _, _ => Iff.rfl
  | .call c, s, l, hsuc, y => by
    unfold runs Monotonicity.spec
    refine exists_congr fun h => and_congr_left fun _ => ?_
    exact bridge_machine_call_iff_of_agree hagree hsuc h
  | .choice p q, s, l, ⟨hp, hq⟩, y =>
    or_congr (bridge_runs_iff_spec hagree p s l hp y)
      (bridge_runs_iff_spec hagree q s l hq y)
  | .seq p q, s, l, ⟨hp, hq⟩, y => by
    unfold runs Monotonicity.spec sequence
    constructor
    · rintro ⟨h, hrun, hrest⟩
      have hsp : Monotonicity.spec p s l h := (bridge_runs_iff_spec hagree p s l hp h).mp hrun
      refine ⟨h, hsp, ?_⟩
      cases h with
      | error e => exact hrest
      | ok nt =>
        rcases nt with ⟨ns, t⟩
        rcases hrest with ⟨k, hk, rfl⟩
        exact ⟨k, (bridge_runs_iff_spec hagree q t l (hq ns t hsp) k).mp hk, rfl⟩
    · rintro ⟨h, hsp, hrest⟩
      have hrun : runs m p s l h := (bridge_runs_iff_spec hagree p s l hp h).mpr hsp
      refine ⟨h, hrun, ?_⟩
      cases h with
      | error e => exact hrest
      | ok nt =>
        rcases nt with ⟨ns, t⟩
        rcases hrest with ⟨k, hk, rfl⟩
        exact ⟨k, (bridge_runs_iff_spec hagree q t l (hq ns t hsp) k).mpr hk, rfl⟩

/-- Multi-call equivalence against `Monotonicity.translated`. -/
theorem bridge_runs_iff_translated {m : Machine Call}
    (hagree : ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, m c s l h ↔ h = .ok r)
    {p : Program Call} {s : State} {l : Layout} (hsuc : SucceededOn p s l) (y : Outcome) :
    runs m p s l y ↔ Monotonicity.translated p s l y :=
  (bridge_runs_iff_spec hagree p s l hsuc y).trans
    (Monotonicity.translated_iff (succeededOn_admitted p s l hsuc) y).symm

/-- Refinement preservation and reflection (`RefinesOn d`) on any domain `d` where both
programs succeed. -/
theorem bridge_refinement_iff {m : Machine Call}
    (hagree : ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, m c s l h ↔ h = .ok r)
    {d : Domain} {p q : Program Call}
    (hp : ∀ s l, d s l → SucceededOn p s l) (hq : ∀ s l, d s l → SucceededOn q s l) :
    RefinesOn d (runs m p) (runs m q) ↔
      RefinesOn d (Monotonicity.translated p) (Monotonicity.translated q) := by
  unfold RefinesOn
  refine forall_congr' fun s => forall_congr' fun l => imp_congr_right fun hd => ?_
  refine forall_congr' fun y => ?_
  rw [bridge_runs_iff_translated hagree (hp s l hd) y,
      bridge_runs_iff_translated hagree (hq s l hd) y]

/-- `SucceededOn` holds for `Monotonicity.mix w x = line [.length w, .put x, .get]`
under a valid layout with backed short buffer and 8-byte result region. -/
theorem mix_succeededOn (w x : UInt64) (s : State) (l : Layout)
    (hx : x.toNat < 16384) (hl : l.valid)
    (hb : Short.backed s l.buffer (Short.width x).toNat)
    (hr : Short.backed s l.result 8) :
    SucceededOn (mix w x) s l := by
  have hmix := Monotonicity.mix_success w x s l hx hl hb hr
  have hadm := Monotonicity.mix_admitted w x hx s l
  obtain ⟨t, ht, _, _⟩ := hmix
  have htr : Monotonicity.translated (mix w x) s l (.ok ([measured w, measured x, measured x], t)) :=
    (ht _).mpr rfl
  have hsp : Monotonicity.spec (mix w x) s l (.ok ([measured w, measured x, measured x], t)) :=
    (Monotonicity.translated_iff hadm _).mp htr
  unfold mix line at hsp ⊢
  simp only [SucceededOn]
  refine ⟨⟨trivial, (measured w, s), rfl⟩, ?_⟩
  intro ns1 t1 h1
  unfold Monotonicity.spec runs Monotonicity.requests Short.callSpec at h1
  rcases h1 with ⟨_, rfl, h1eq⟩
  simp only [Except.map, Except.ok.injEq, Prod.mk.injEq] at h1eq
  rcases h1eq with ⟨rfl, rfl⟩
  unfold Monotonicity.spec runs sequence Monotonicity.requests at hsp
  rcases hsp with ⟨hL, ⟨_, rfl, rfl⟩, hRest1⟩
  simp only [Short.callSpec, Except.map] at hRest1
  rcases hRest1 with ⟨k1, ⟨hP, ⟨_, rfl, rfl⟩, hRest2⟩, hk1eq⟩
  cases hp : Short.putSpec x t1 l with
  | error e =>
    simp only [hp, Except.map] at hRest2
    rw [hRest2] at hk1eq
    simp at hk1eq
  | ok pRes =>
    rcases pRes with ⟨nP, tP⟩
    refine ⟨⟨hx, (nP, tP), hp⟩, ?_⟩
    intro ns2 t2 h2
    unfold Monotonicity.spec runs Monotonicity.requests Short.callSpec at h2
    rcases h2 with ⟨_, rfl, h2eq⟩
    simp only [hp, Except.map, Except.ok.injEq, Prod.mk.injEq] at h2eq
    rcases h2eq with ⟨rfl, rfl⟩
    simp only [hp, Except.map] at hRest2
    rcases hRest2 with ⟨k2, ⟨hG, ⟨_, rfl, rfl⟩, hRest3⟩, hk2eq⟩
    cases hg : Short.getSpec t2 l with
    | error e =>
      simp only [hg, Except.map] at hRest3
      rw [hRest3] at hk2eq
      rw [hk2eq] at hk1eq
      simp at hk1eq
    | ok gRes =>
      rcases gRes with ⟨nG, tG⟩
      have hadmPut : Short.shortInput t2 l := by
        have hstep := hadm.2 [measured w] t1 (by
          unfold Monotonicity.spec runs Monotonicity.requests Short.callSpec
          exact ⟨.ok (measured w, t1), rfl, rfl⟩)
        exact (hstep.2 [nP] t2 (by
          unfold Monotonicity.spec runs Monotonicity.requests Short.callSpec
          exact ⟨.ok (nP, t2), hp.symm, rfl⟩)).1
      exact ⟨⟨hadmPut, (nG, tG), hg⟩, fun _ _ _ => trivial⟩

theorem vexBridgeMachine_agrees {lenBs codecBs : List Vex.Raw.Block} {lf cf : Nat}
    (hlen : ∀ (x : UInt64) (s : State), Vex.runLength lenBs lf x s = .ok (measured x, s))
    (hput : ∀ x s s' l n, x.toNat < 16384 → Short.putSpec x s l = .ok (n, s') →
      Vex.invokeCodec codecBs .put l x s cf = .ok (n, s'))
    (hget : ∀ s s' l n, Short.shortInput s l → Short.getSpec s l = .ok (n, s') →
      Vex.invokeCodec codecBs .get l 0 s cf = .ok (n, s')) :
    ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, vexBridgeMachine lenBs codecBs lf cf c s l h ↔ h = .ok r := by
  intro c s l r hall hspec h
  rcases r with ⟨n, s'⟩
  unfold vexBridgeMachine
  cases c with
  | length x =>
    simp only [Short.callSpec, Except.ok.injEq, Prod.mk.injEq] at hspec
    rcases hspec with ⟨rfl, rfl⟩
    simp [hall, hlen]
  | put x =>
    have hv := hput x s s' l n hall hspec
    simp [hall, hv]
  | get =>
    have hv := hget s s' l n hall hspec
    simp [hall, hv]

theorem ghidraBridgeMachine_agrees {lenP : List Instr} {codecP : List Codec.Instr} {lf cf : Nat}
    (hlen : ∀ (x : UInt64) (s : State),
      Silmaril.Machine.Ghidra.Varint.VexGhidra.runGhidraLength lenP lf x s = .ok (measured x, s))
    (hput : ∀ x s s' l n, x.toNat < 16384 → Short.putSpec x s l = .ok (n, s') →
      Codec.invoke codecP .put l x s cf = .ok (n, s'))
    (hget : ∀ s s' l n, Short.shortInput s l → Short.getSpec s l = .ok (n, s') →
      Codec.invoke codecP .get l 0 s cf = .ok (n, s')) :
    ∀ c s l r, c.allowed s l → Short.callSpec c s l = .ok r →
      ∀ h, ghidraBridgeMachine lenP codecP lf cf c s l h ↔ h = .ok r := by
  intro c s l r hall hspec h
  rcases r with ⟨n, s'⟩
  unfold ghidraBridgeMachine
  cases c with
  | length x =>
    simp only [Short.callSpec, Except.ok.injEq, Prod.mk.injEq] at hspec
    rcases hspec with ⟨rfl, rfl⟩
    simp [hall, hlen]
  | put x =>
    have hg := hput x s s' l n hall hspec
    simp [hall, hg]
  | get =>
    have hg := hget s s' l n hall hspec
    simp [hall, hg]

theorem mixReady_inhabited : mixReady mixWitnessState mixWitnessLayout := by
  refine ⟨by decide, ?_, ?_⟩
  · simp [Short.backed, mixWitnessState, mixWitnessLayout]
  · simp [Short.backed, mixWitnessState, mixWitnessLayout]

theorem mix_succeededOn_of_mixReady (w x : UInt64) (hx : x.toNat < 16384)
    {s : State} {l : Layout} (hr : mixReady s l) :
    SucceededOn (mix w x) s l := by
  refine mix_succeededOn w x s l hx hr.1 ?_ hr.2.2
  have hw : (Short.width x).toNat ≤ 2 := by
    unfold Short.width
    split <;> decide
  exact ⟨hr.2.1.1, Nat.le_trans (Nat.add_le_add_left hw _) hr.2.1.2⟩

/-- Unified concrete #10174 monotonicity, refinement, and round-trip theorem for ALL five
bridge artifact machines (`VexRaw`, `G → V`, `V → G`, `V → G → V`, `G → V → G`). -/
theorem bridge_all_five_monotonicity_and_mix :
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
      (∀ d p q, (∀ s l, d s l → SucceededOn p s l) → (∀ s l, d s l → SucceededOn q s l) →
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
         ¬ RefinesOn mixReady (runs mGVG (.choice (mix w 128) (mix w 129))) (runs mGVG (mix w 128)))) := by
  obtain ⟨gVex, vGhidra, vgv, gvg, hgv, hvg, hvgv, hgvg, _, _, hputAll, hgetAll⟩ :=
    codec_short_all_six_agree
  have hA1 := vexBridgeMachine_agrees
    (fun x s => (length_bidirectional_all_agree x s).1)
    (fun x s s' l n hx hs => (hputAll x s s' l n hx hs).2.1)
    (fun s s' l n hi hs => (hgetAll s s' l n hi hs).2.1)
  have hA2 := vexBridgeMachine_agrees
    (fun x s => (length_bidirectional_all_agree x s).2.2.2.1)
    (fun x s s' l n hx hs => (hputAll x s s' l n hx hs).2.2.1)
    (fun s s' l n hi hs => (hgetAll s s' l n hi hs).2.2.1)
  have hA3 := ghidraBridgeMachine_agrees
    (lenP := lengthPacketsToInstrs vexLengthFixtureAsPackets) (lf := 13) (cf := 5)
    (fun x s => (length_bidirectional_all_agree x s).2.2.1)
    (fun x s s' l n hx hs => (hputAll x s s' l n hx hs).2.2.2.1)
    (fun s s' l n hi hs => (hgetAll s s' l n hi hs).2.2.2.1)
  have hA4 := vexBridgeMachine_agrees
    (lenBs := lengthRoundTripVGV) (codecBs := vgv) (lf := 13) (cf := 5)
    (fun x s => (length_bidirectional_all_agree x s).2.2.2.2.1)
    (fun x s s' l n hx hs => (hputAll x s s' l n hx hs).2.2.2.2.1)
    (fun s s' l n hi hs => (hgetAll s s' l n hi hs).2.2.2.2.1)
  have hA5 := ghidraBridgeMachine_agrees
    (lenP := lengthPacketsToInstrs lengthRoundTripGVGPackets)
    (lf := budget + 1) (cf := Codec.budget + 1)
    (fun x s => (length_bidirectional_all_agree x s).2.2.2.2.2)
    (fun x s s' l n hx hs => (hputAll x s s' l n hx hs).2.2.2.2.2)
    (fun s s' l n hi hs => (hgetAll s s' l n hi hs).2.2.2.2.2)
  refine ⟨ghidraLengthFixtureAsVex, vexLengthFixtureAsPackets, lengthRoundTripVGV,
    lengthRoundTripGVGPackets, gVex, vGhidra, vgv, gvg,
    ghidraLengthFixture_to_vex_ok, vexLengthFixture_to_packets_ok,
    lengthRoundTrip_VGV_ok, lengthRoundTrip_GVG_ok,
    hgv, hvg, hvgv, hgvg, ?_, ?_, ?_, ?_⟩
  · intro p s l hsuc y
    exact ⟨bridge_runs_iff_translated hA1 hsuc y,
           bridge_runs_iff_translated hA2 hsuc y,
           bridge_runs_iff_translated hA3 hsuc y,
           bridge_runs_iff_translated hA4 hsuc y,
           bridge_runs_iff_translated hA5 hsuc y⟩
  · intro d p q hp hq
    exact ⟨bridge_refinement_iff hA1 hp hq,
           bridge_refinement_iff hA2 hp hq,
           bridge_refinement_iff hA3 hp hq,
           bridge_refinement_iff hA4 hp hq,
           bridge_refinement_iff hA5 hp hq⟩
  · intro w x s l hx hmr
    have hw : (Short.width x).toNat ≤ 2 := by unfold Short.width; split <;> decide
    obtain ⟨t, ht, hev, hbytes⟩ := Monotonicity.mix_success w x s l hx hmr.1
      ⟨hmr.2.1.1, Nat.le_trans (Nat.add_le_add_left hw _) hmr.2.1.2⟩ hmr.2.2
    have hsuc := mix_succeededOn_of_mixReady w x hx hmr
    refine ⟨t, ?_, ?_, hev, hbytes⟩
    · intro y; rw [bridge_runs_iff_translated hA4 hsuc y]; exact ht y
    · intro y; rw [bridge_runs_iff_translated hA5 hsuc y]; exact ht y
  · intro w
    have hs128 : ∀ s l, mixReady s l → SucceededOn (mix w 128) s l :=
      fun _ _ hr => mix_succeededOn_of_mixReady w 128 (by decide) hr
    have hs129 : ∀ s l, mixReady s l → SucceededOn (mix w 129) s l :=
      fun _ _ hr => mix_succeededOn_of_mixReady w 129 (by decide) hr
    have hsCh : ∀ s l, mixReady s l → SucceededOn (.choice (mix w 128) (mix w 129)) s l :=
      fun s l hr => ⟨hs128 s l hr, hs129 s l hr⟩
    have hnot : ¬ RefinesOn mixReady
        (Monotonicity.translated (.choice (mix w 128) (mix w 129)))
        (Monotonicity.translated (mix w 128)) := by
      intro href
      have hb128 : Short.backed mixWitnessState mixWitnessLayout.buffer (Short.width 128).toNat :=
        ⟨mixReady_inhabited.2.1.1, Nat.le_trans (Nat.add_le_add_left (by decide) _) mixReady_inhabited.2.1.2⟩
      have hb129 : Short.backed mixWitnessState mixWitnessLayout.buffer (Short.width 129).toNat :=
        ⟨mixReady_inhabited.2.1.1, Nat.le_trans (Nat.add_le_add_left (by decide) _) mixReady_inhabited.2.1.2⟩
      obtain ⟨t128, ht128, hev128, _⟩ := Monotonicity.mix_success w 128 mixWitnessState
        mixWitnessLayout (by decide) mixReady_inhabited.1 hb128 mixReady_inhabited.2.2
      obtain ⟨t129, ht129, hev129, _⟩ := Monotonicity.mix_success w 129 mixWitnessState
        mixWitnessLayout (by decide) mixReady_inhabited.1 hb129 mixReady_inhabited.2.2
      have h129 : Monotonicity.translated (.choice (mix w 128) (mix w 129))
          mixWitnessState mixWitnessLayout (.ok ([measured w, measured 129, measured 129], t129)) :=
        Or.inr ((ht129 _).mpr rfl)
      have h128 := (ht128 _).mp (href mixWitnessState mixWitnessLayout mixReady_inhabited _ h129)
      simp only [Except.ok.injEq, Prod.mk.injEq] at h128
      rw [h128.2] at hev129
      rw [hev128] at hev129
      simp at hev129
    have hfwd : RefinesOn mixReady
        (Monotonicity.translated (mix w 128))
        (Monotonicity.translated (.choice (mix w 128) (mix w 129))) :=
      fun _ _ _ _ hy => Or.inl hy
    exact ⟨⟨(bridge_refinement_iff hA4 hs128 hsCh).mpr hfwd,
            fun h => hnot ((bridge_refinement_iff hA4 hsCh hs128).mp h)⟩,
           ⟨(bridge_refinement_iff hA5 hs128 hsCh).mpr hfwd,
            fun h => hnot ((bridge_refinement_iff hA5 hsCh hs128).mp h)⟩⟩

end Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra
