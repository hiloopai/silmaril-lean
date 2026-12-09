module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesBytesWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesCompileWat.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesPipeline.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.Param.KTreesSpaces.Thms

@[expose] public section

/-! # Proofs: Wax's default `.wax` WAT mode on the KTree profile

* Type and function fields print the same in both modes at every indentation.
  `renderModule_wax_of_plain` transfers the successful plain layout to Wax mode.
* `compileWat`: `compileWat_mode_of_parse_lower` (the seam, for either mode),
  `compileWat_wax_ktreesAst`, `compileWat_wax_eq_plain`.
* Compositions: `roundTrip_wax`, `bytes_wax_core`.
-/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.KTreesWatMode

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Conditions
open Silmaril.Wasm.Wax.Full.Decompile Silmaril.Wasm.Wax.Full.Decompile.Param

/-! ## Staged field equality -/

/-- A type field prints the same in both modes. -/
theorem fieldLines_types (mode : Wat.Mode) (d : Nat) (r : Array _) :
    Wat.fieldLines mode d (.types r) = Wat.fieldLines .plain d (.types r) := rfl

/-- A function field prints the same in both modes. -/
theorem fieldLines_func (mode : Wat.Mode) (d : Nat) (id tu locals body ex prio) :
    Wat.fieldLines mode d (.func id tu locals body ex prio) =
      Wat.fieldLines .plain d (.func id tu locals body ex prio) := rfl

theorem fieldLines_ktrees (fs : List (String × KFn)) (d : Nat) :
    ∀ f ∈ (ktreesLowered fs).fields, Wat.fieldLines .wax d f = Wat.fieldLines .plain d f := by
  intro f hf
  simp only [ktreesLowered, List.mem_cons, List.mem_map] at hf
  rcases hf with rfl | rfl | ⟨⟨p, i⟩, _, rfl⟩
  · exact fieldLines_types _ _ _
  · exact fieldLines_types _ _ _
  · exact fieldLines_func _ _ _ _ _ _ _ _

/-- **The `.wax` renderer** prints the lowered KTree module as exactly `ktreesWatText fs`. -/
theorem renderModule_wax_ktrees (fs : List (String × KFn)) (hlen : fs.length < 2 ^ 32)
    (hcalls : callsOk fs = true) :
    Wat.renderModule .wax (ktreesLowered fs) = .ok (ktreesWatText fs) :=
  renderModule_wax_of_plain (preLayout_ktreesLowered fs) (fieldLines_ktrees fs)
    (renderModule_ktreesLowered fs hlen hcalls)

/-! ## `compileWat` in either mode -/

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
