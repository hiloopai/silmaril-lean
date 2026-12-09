module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Thms

@[expose] public section

/-! # Proofs: Wax's default `.wax` WAT mode on the KTree profile

* Staged field equality: `check_ktrees` (the `.wax` sugar check succeeds, as the first half of
  the existing `expandChecked_ktreesLowered`), `fieldLines_types`, `fieldLines_func`,
  `fieldLines_ktrees` (type and function fields print the same in both modes: `fieldLines`
  consults the mode only for annotation, alias, `@string` and `@if` fields), `mapM_congr`.
* Renderer: `renderModule_wax` and `renderModule_plain` reduce both modes to the shared line
  assembly `finish`; `finish_ktrees`, `noIf_of_plain`, `renderModule_wax_ktrees`.
* `compileWat`: `compileWat_mode_of_parse_lower` (the seam, for either mode),
  `compileWat_wax_ktreesAst`, `compileWat_wax_eq_plain`.
* Compositions: `roundTrip_wax`, `bytes_wax_core`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Staged field equality -/

/-- The `.wax` sugar check succeeds: it is the first half of `expandChecked`. -/
theorem check_ktrees (fs : List (String × KFn)) :
    SugarExpand.check (ktreesLowered fs) = .ok () := by
  have h := expandChecked_ktreesLowered fs
  unfold SugarExpand.expandChecked at h
  cases hc : SugarExpand.check (ktreesLowered fs) with
  | error e => rw [hc] at h; cases h
  | ok u => rfl

/-- A type field prints the same in both modes. -/
theorem fieldLines_types (mode : Wat.Mode) (d : Nat) (r : Array _) :
    Wat.fieldLines mode d (.types r) = Wat.fieldLines .plain d (.types r) := rfl

/-- A function field prints the same in both modes. -/
theorem fieldLines_func (mode : Wat.Mode) (d : Nat) (id tu locals body ex prio) :
    Wat.fieldLines mode d (.func id tu locals body ex prio) =
      Wat.fieldLines .plain d (.func id tu locals body ex prio) := rfl

theorem fieldLines_ktrees (fs : List (String × KFn)) :
    ∀ f ∈ (ktreesLowered fs).fields, Wat.fieldLines .wax 0 f = Wat.fieldLines .plain 0 f := by
  intro f hf
  simp only [ktreesLowered, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | rfl | ⟨⟨p, i⟩, _, rfl⟩
  · exact fieldLines_types _ _ _
  · exact fieldLines_types _ _ _
  · exact fieldLines_func _ _ _ _ _ _ _ _

theorem mapM_congr {α β ε : Type} (f g : α → Except ε β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = g x) → xs.mapM f = xs.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.mapM_cons, List.mapM_cons, h x List.mem_cons_self,
      mapM_congr f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- The line assembly both modes share, for an unnamed module. -/
def finish (mode : Wat.Mode) (m : Target.Text.Module) : Except String String := do
  let ls ← (m.fields.mapM (Wat.fieldLines mode 0)).map List.flatten
  pure (String.join (ls.map fun l => l.render ++ "\n"))

theorem renderModule_wax (m : Target.Text.Module) (hn : m.name = none) :
    Wat.renderModule .wax m = (do SugarExpand.check m; finish .wax m) := by
  obtain ⟨name, fields⟩ := m
  cases hn
  unfold Wat.renderModule finish
  simp only [reduceCtorEq, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  cases SugarExpand.check _ <;> rfl

theorem renderModule_plain (m : Target.Text.Module) (hn : m.name = none)
    (hi : m.fields.any Wat.hasIfAnnotation = false)
    (hpre : (do Aliases.expand (Resolve.declareRefs (← SugarExpand.expandChecked m))) = .ok m) :
    Wat.renderModule .plain m = finish .plain m := by
  unfold Wat.renderModule
  simp only [hi, Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_true]
  cases he : SugarExpand.expandChecked m with
  | error e => rw [he] at hpre; cases hpre
  | ok m1 =>
    rw [he] at hpre
    simp only [bind, Except.bind] at hpre ⊢
    rw [hpre]
    obtain ⟨name, fields⟩ := m
    cases hn
    rfl

theorem finish_ktrees (fs : List (String × KFn)) :
    finish .wax (ktreesLowered fs) = finish .plain (ktreesLowered fs) := by
  unfold finish
  rw [mapM_congr _ _ _ (fieldLines_ktrees fs)]

theorem noIf_of_plain {m : Target.Text.Module} {s : String}
    (h : Wat.renderModule .plain m = .ok s) : m.fields.any Wat.hasIfAnnotation = false := by
  cases hb : m.fields.any Wat.hasIfAnnotation with
  | false => rfl
  | true =>
    unfold Wat.renderModule at h
    simp only [hb, decide_true, Bool.and_self, ↓reduceIte] at h
    cases h

/-- **The `.wax` renderer** prints the lowered KTree module as exactly `ktreesWatText fs`. -/
theorem renderModule_wax_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Wat.renderModule .wax (ktreesLowered fs) = .ok (ktreesWatText fs) := by
  have hp := renderModule_ktreesLowered fs hlen hcalls
  rw [renderModule_wax _ rfl, check_ktrees]
  show finish .wax (ktreesLowered fs) = _
  rw [finish_ktrees, ← renderModule_plain _ rfl (noIf_of_plain hp) (preLayout_ktreesLowered fs)]
  exact hp

/-! ## `compileWat` in either mode -/

theorem compileWat_mode_of_parse_lower (mode : Wat.Mode) {s : String} {p : Module Loc}
    {L : Target.Text.Module} (hp : parseString s = .ok p) (hc : Pipeline.openConds p = [])
    (hl : Lower.lowerModule p = .ok L) :
    Pipeline.compileWat {} mode s.toUTF8 = (Wat.renderModule mode L).mapError .encode := by
  have hbytes : parseBytes s.toUTF8 = .ok p := hp
  unfold Pipeline.compileWat
  simp only [frontEnd, hbytes, specialize, Except.mapError, bind, Except.bind,
    hc, List.isEmpty_nil, ↓reduceIte]
  show Pipeline.toWat {} mode p = _
  unfold Pipeline.toWat
  have hopts : Pipeline.moduleOptions {} = ({} : Lower.ModuleOptions) := rfl
  rw [hopts, hl]
  rfl

theorem compileWat_ktreesText_total (mode : Wat.Mode) (fs : List (String × KFn))
    (hlen : fs.length < 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    Pipeline.compileWat {} mode (ktreesText fs).toUTF8 = .ok (ktreesWatText fs) := by
  obtain ⟨p, hp, hsame⟩ := parseString_ktreesText fs
  have hL := lowerKTrees_of_ktreesElabsTo_total fs hnd (ktreesElabsTo_of_callsOk fs hcalls)
  rw [compileWat_mode_of_parse_lower mode hp
    (openConds_of_sameUpToLoc hsame (occModule_ktreesAst fs)) (hL p hsame)]
  cases mode with
  | wax => rw [renderModule_wax_ktrees fs hlen hcalls]; rfl
  | plain => rw [renderModule_ktreesLowered fs hlen hcalls]; rfl

theorem bridgeProjection_ktreesText_total (fs : List (String × KFn))
    (hlen : fs.length ≤ 2 ^ 32) (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true) :
    CoreWat.bridgeProjection (ktreesText fs) = .ok (ktreesMod fs) := by
  obtain ⟨p, hp, hsame⟩ := parseBytes_ktreesText fs
  simp only [CoreWat.bridgeProjection, frontEnd, hp, specialize, Except.mapError, bind, Except.bind]
  exact compileCore_ktreesAst_of_total fs hlen hnd hcalls (ktreesElabsTo_of_callsOk fs hcalls)
    p hsame

/-- **Production `compileWat {} .wax`** on the rendered profile returns `ktreesWatText fs`. -/
theorem compileWat_wax_ktreesAst (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (_hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .wax s.toUTF8 = .ok (ktreesWatText fs) :=
  ⟨_, render_ktreesAst fs, compileWat_ktreesText_total .wax fs hlen hnd hcalls⟩

/-- Both modes of production `compileWat` agree on the rendered profile. -/
theorem compileWat_wax_eq_plain (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) :
    ∃ s, Render.render (ktreesAst fs) = .ok s ∧
      Pipeline.compileWat {} .wax s.toUTF8 = Pipeline.compileWat {} .plain s.toUTF8 := by
  obtain ⟨s, hr, hw⟩ := compileWat_wax_ktreesAst fs hlen hnd hcalls hd
  obtain ⟨s', hr', hp⟩ := compileWat_ktreesAst fs hlen hnd hcalls hd
  rw [hr] at hr'
  cases hr'
  exact ⟨s, hr, by rw [hw, hp]⟩

/-- The `.wax` round trip as one `Option` computation. -/
theorem roundTrip_wax (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32) :
    ((Convert.decompile (ktreesMod fs)).toOption.bind fun a =>
      (Render.render a).toOption.bind fun s =>
        (Pipeline.compileWat {} .wax s.toUTF8).toOption.bind CoreWat.textCore) =
      some (ktreesMod fs) := by
  obtain ⟨s, hr, hw⟩ := compileWat_wax_ktreesAst fs hlen hnd hcalls hd
  rw [decompile_ktreesMod fs hlen hnd hcalls, Except.toOption, Option.bind_some, hr,
    Except.toOption, Option.bind_some, hw, Except.toOption, Option.bind_some,
    textCore_ktreesWatText fs hlen hcalls hn]

/-- Accepted bytes through Wax and `.wax` WAT back to the decoded Core module. -/
theorem bytes_wax_core (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hnd : (fs.map Prod.fst).Nodup) (hcalls : callsOk fs = true)
    (hd : ∀ p ∈ fs, p.2.2.elabDepth ≤ 99998) (hn : ∀ p ∈ fs, p.1.toUTF8.size < 2 ^ 32)
    {b : ByteArray} (hdec : Silmaril.Wasm.Binary.Core.Decode.decodeModule b = .ok (ktreesMod fs)) :
    Convert.decompileBytes b = .ok (ktreesAst fs) ∧
      ∃ s, Render.render (ktreesAst fs) = .ok s ∧
        Pipeline.compileWat {} .wax s.toUTF8 = .ok (ktreesWatText fs) ∧
        CoreWat.textCore (ktreesWatText fs) = some (ktreesMod fs) := by
  obtain ⟨s, hr, hw⟩ := compileWat_wax_ktreesAst fs hlen hnd hcalls hd
  exact ⟨decompileBytes_ktreesMod_of_decode fs hlen hnd hcalls hdec, s, hr, hw,
    textCore_ktreesWatText fs hlen hcalls hn⟩

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode
