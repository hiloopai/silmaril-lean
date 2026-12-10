module

public import Silmaril.Wasm.Wax.Full.Compile.Preservation.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation.Expansion
import Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation.Guard
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Domain.Thms
import Silmaril.Wasm.Wax.Full.Compile.Binary.Decode.Bridge.Thms

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation

open Silmaril.Wasm.Wax.Full Pipeline SugarExpand Bridge Binary.Decode
open Silmaril.Wasm.Wax.Full.Preservation

theorem render_expand {t : Target.Text.Module} (h : check t = .ok ()) :
    Wat.renderModule .plain (expand t) = Wat.renderModule .plain t := by
  have he : expandChecked t = .ok (expand t) := by rw [expandChecked, h]; rfl
  unfold Wat.renderModule
  rw [guard_expand h, expandChecked_expand, he]
  simp only [↓reduceIte]

private theorem checked {opts : Resolve.Options} {t : Target.Text.Module} {o : Target.Output}
    (hr : Resolve.module_ opts t = .ok o) : check t = .ok () := by
  unfold Resolve.module_ expandChecked at hr
  cases hc : check t with
  | ok => rfl
  | error => rw [hc] at hr; contradiction

theorem outputBytes_core {o : Target.Output} {b : ByteArray}
    (hb : Binary.outputBytes o = .ok b) (hc : inCoreModule o.payload = true) :
    ∃ m l, toCoreModule o.payload = .ok (m, l) ∧ toTargetModule m l = .ok o.payload ∧
      (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧ d.output.payload = o.payload ∧
        toCoreModule d.output.payload = .ok (m, l) ∧
        d.outside = [] ∧ d.normalized = [] ∧ d.extras = []) := by
  obtain ⟨m, l, hp, ht, _⟩ := exactInverse_target hc
  refine ⟨m, l, hp, ht, ?_⟩
  intro r
  obtain ⟨d, hd, he, _, _, flags⟩ := decodeModule_outputBytes_code o r.payload r.functions
    r.ordinals r.hints r.priorities r.positive r.covered hb
  rw [types_norm_of_toCoreModule hp] at he
  exact ⟨d, hd, he, by rw [he]; exact hp, flags⟩

-- Both branches of the open-conditional case refuse binary emission, even
-- when the combined conditional lowering itself succeeds.
private theorem compile_stages {opts : Options} {src b : ByteArray}
    (h : compile opts src = .ok b) :
    ∃ p o, frontEnd opts src = .ok p ∧ openConds p = [] ∧
      toOutput opts p = .ok o ∧ Binary.outputBytes o = .ok b := by
  unfold compile at h
  cases hf : frontEnd opts src with
  | error => rw [hf] at h; contradiction
  | ok p =>
    simp only [hf, Except.mapError, bind, Except.bind] at h
    cases hc : openConds p with
    | cons =>
      rw [hc] at h
      cases hl : lowerConditional opts p with
      | ok => rw [hl] at h; contradiction
      | error e =>
        rw [hl] at h
        cases he : reportedBeforeRefusal e <;> simp [he,
          throw, throwThe, MonadExceptOf.throw] at h
    | nil =>
      rw [hc] at h
      cases ho : toOutput opts p with
      | error => rw [ho] at h; contradiction
      | ok o =>
        rw [ho] at h
        change (Binary.outputBytes o).mapError Pipeline.Error.encode = .ok b at h
        cases hb : Binary.outputBytes o <;> rw [hb] at h
        · contradiction
        · cases h
          exact ⟨p, o, rfl, hc, ho, hb⟩

private theorem output_stages {opts : Options} {p : Module Loc} {o : Target.Output}
    (h : toOutput opts p = .ok o) :
    ∃ t, Lower.lowerModule p (moduleOptions opts) = .ok t ∧
      Resolve.module_ (resolveOptions opts) t = .ok o ∧
      Validate.checkModule o.payload (Lower.customDescriptorsOn p (moduleOptions opts)) = .ok := by
  unfold toOutput at h
  cases hl : Lower.lowerModule p (moduleOptions opts) with
  | error => rw [hl] at h; contradiction
  | ok t =>
    simp only [hl, Except.mapError, bind, Except.bind] at h
    cases hr : Resolve.module_ (resolveOptions opts) t with
    | error => rw [hr] at h; contradiction
    | ok out =>
      simp only [hr] at h
      unfold validate at h
      cases hv : Validate.checkModule out.payload (Lower.customDescriptorsOn p (moduleOptions opts))
        <;> rw [hv] at h
      · cases h; exact ⟨t, rfl, hr, hv⟩
      all_goals contradiction

theorem compile_commutes {opts : Options} {src b : ByteArray}
    (h : compile opts src = .ok b) :
    ∃ p t o, frontEnd opts src = .ok p ∧ openConds p = [] ∧
      Lower.lowerModule p (moduleOptions opts) = .ok t ∧ check t = .ok () ∧
      compileWat opts .plain src = (Wat.renderModule .plain (expand t)).mapError Pipeline.Error.encode ∧
      Resolve.module_ (resolveOptions opts) t = .ok o ∧
      Resolve.module_ (resolveOptions opts) (expand t) = .ok o ∧
      Validate.checkModule o.payload (Lower.customDescriptorsOn p (moduleOptions opts)) = .ok ∧
      Binary.outputBytes o = .ok b ∧
      (inCoreModule o.payload = true →
        ∃ m l, toCoreModule o.payload = .ok (m, l) ∧ toTargetModule m l = .ok o.payload ∧
          (ReaderDomain o → ∃ d, decodeModule b = .ok d ∧ d.output.payload = o.payload ∧
            toCoreModule d.output.payload = .ok (m, l) ∧
            d.outside = [] ∧ d.normalized = [] ∧ d.extras = [])) := by
  obtain ⟨p, o, hf, hc, ho, hb⟩ := compile_stages h
  obtain ⟨t, hl, hr, hv⟩ := output_stages ho
  have ht := checked hr
  refine ⟨p, t, o, hf, hc, hl, ht, ?_, hr, (resolve_expand _ ht).trans hr,
    hv, hb, outputBytes_core hb⟩
  unfold compileWat toWat
  simp only [hf, hc, hl, render_expand ht, Except.mapError, bind, Except.bind,
    List.isEmpty_nil, ↓reduceIte]

private theorem render_checked {t : Target.Text.Module} {s : String}
    (h : Wat.renderModule .plain t = .ok s) : check t = .ok () := by
  cases hc : check t with
  | ok => rfl
  | error =>
    unfold Wat.renderModule expandChecked at h
    rw [hc] at h
    cases hg : t.fields.any Wat.hasIfAnnotation <;> rw [hg] at h <;> contradiction

theorem compileWat_plain_iff {opts : Options} {src : ByteArray} {s : String} :
    compileWat opts .plain src = .ok s ↔
      ∃ p t, frontEnd opts src = .ok p ∧ openConds p = [] ∧
        Lower.lowerModule p (moduleOptions opts) = .ok t ∧ check t = .ok () ∧
        Wat.renderModule .plain (expand t) = .ok s := by
  constructor
  · intro h
    unfold compileWat at h
    cases hf : frontEnd opts src with
    | error => rw [hf] at h; contradiction
    | ok p =>
      simp only [hf, Except.mapError, bind, Except.bind] at h
      cases hc : openConds p with
      | cons =>
        rw [hc] at h
        cases hl : lowerConditional opts p with
        | ok => rw [hl] at h; contradiction
        | error e =>
          rw [hl] at h
          cases he : reportedBeforeRefusal e <;>
            simp [he, throw, throwThe, MonadExceptOf.throw] at h
      | nil =>
        rw [hc] at h
        change toWat opts .plain p = .ok s at h
        unfold toWat at h
        cases hl : Lower.lowerModule p (moduleOptions opts) with
        | error => rw [hl] at h; contradiction
        | ok t =>
          rw [hl] at h
          change (Wat.renderModule .plain t).mapError Pipeline.Error.encode = .ok s at h
          cases hr : Wat.renderModule .plain t <;> rw [hr] at h
          · contradiction
          · cases h
            have ht := render_checked hr
            exact ⟨p, t, rfl, hc, hl, ht, (render_expand ht).trans hr⟩
  · rintro ⟨p, t, hf, hc, hl, ht, hr⟩
    rw [render_expand ht] at hr
    simp only [compileWat, toWat, hf, hc, hl, hr, Except.mapError, bind, Except.bind,
      List.isEmpty_nil, ↓reduceIte]

end Silmaril.Proofs.Wasm.Wax.Full.Compile.Preservation
