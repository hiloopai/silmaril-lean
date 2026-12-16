module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Instance
import Silmaril.Wasm.Execution.Core.Properties

/-! Lifting actual body reductions through the call label and frame. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation Numerics
variable {H : Type} {s t : Store H} {mi : ModuleInst} {P : Profile} {host : HostSemantics H}
  {a n base : Nat} {b : Bodies} {r : Result} {g : Frame} {vs : List Val}

theorem expand (e : Export) :
    Expand e.defined (Ty.funcOf (e.params.map liftVal) [liftVal e.result]) := by
  cases e <;> exact Expand.iff.mpr rfl

theorem installed_prefix (hi : Installed s mi n base b) (keep : s.funcs <+: t.funcs) :
    Installed t mi n base b := by
  refine ⟨hi.lookup, hi.index, hi.typeAt, fun e => ?_⟩
  obtain ⟨fs, eq⟩ := keep
  rw [← eq, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hi.atFunc e)).1]
  exact hi.atFunc e

private theorem exitLabel (k : Nat) :
    Step P host ⟨t, g, [.label k [] r.toAdmin]⟩ ⟨t, g, r.toAdmin⟩ := by
  cases r with
  | values => exact .labelVals
  | trap => exact .trapLabel
  | throw => exact .throwRefLabel

private theorem exitFrame (outer : Frame) (k : Nat) (len : ∀ ys, r = .values ys → ys.length = k) :
    Step P host ⟨t, outer, [.frame k g r.toAdmin]⟩ ⟨t, outer, r.toAdmin⟩ := by
  cases r with
  | values ys => exact .frameVals (len ys rfl)
  | trap => exact .trapFrame
  | throw => exact .throwRefFrame

theorem callRef_body {dt : DefType} {fn : Func} {ps rs : List CValType} (outer : Frame)
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm fn⟩)
    (he : Expand dt (Ty.funcOf ps rs)) (argc : vs.length = ps.length)
    (len : ∀ ys, r = .values ys → ys.length = rs.length)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩ ⟨t, g, r.toAdmin⟩) :
    Steps P host ⟨s, outer, vals vs ++ [.ref (.func a), .callRefType dt]⟩ ⟨t, outer, r.toAdmin⟩ := by
  have start := Step.callRefFunc (P := P) (host := host) (f := outer) (vs := vs)
    (c := .callRefType dt) trivial hf he (by simpa only [Ty.length_ofList] using argc) rfl
  simp only [Ty.length_ofList] at start
  exact start.steps.trans ((Steps.frame (body.label.tail (exitLabel _))).tail (exitFrame outer _ len))

theorem finishes {dt : DefType} {fn : Func} {ps rs : List CValType}
    (hf : s.funcs[a]? = some ⟨dt, mi, .wasm fn⟩)
    (he : Expand dt (Ty.funcOf ps rs)) (argc : vs.length = ps.length)
    (len : ∀ ys, r = .values ys → ys.length = rs.length)
    (body : Steps P host ⟨s, Frame.forCall mi vs fn.locals, expression fn.body⟩ ⟨t, g, r.toAdmin⟩) :
    Entry.Finishes P host (invoke s a vs) ⟨t, {}, r.toAdmin⟩ r := by
  refine ⟨?_, rfl⟩
  simp only [invoke, hf, Option.map_some, Option.getD_some]
  exact callRef_body {} hf he argc len body

theorem invokeOk_iff (hi : Installed s mi n base b) (e : Export) :
    InvokeOk s (base + e.ordinal) vs ↔ List.Forall₂ (ValOk s) vs (e.params.map liftVal) := by
  constructor
  · rintro ⟨fi, ps, rs, hf, hex, hvs⟩
    rw [hi.atFunc e, Option.some.injEq] at hf
    subst fi
    have eq := Expand.func_eq hex (expand e)
    have hp := (Ty.func.inj eq).1
    simpa only [hp, Ty.toList_ofList] using hvs
  · intro hvs
    exact ⟨_, _, _, hi.atFunc e, expand e, by simpa only [Ty.toList_ofList]⟩

theorem installed_extend (hi : Installed s mi n base b) (he : Extend s t) :
    Installed t mi n base b := by
  refine ⟨hi.lookup, hi.index, hi.typeAt, fun e => ?_⟩
  obtain ⟨⟨d, m, code⟩, at_, hd, hm, hc, _⟩ := he.funcs.get (hi.atFunc e)
  have hcode := hc _ rfl
  cases hd
  cases hm
  cases hcode
  exact at_

private theorem preserves (hh : HostOk host) {c c' : Config H} {rt : List CValType}
    (hc : ConfigOk c rt) (hi : Installed c.store mi n base b) (steps : Steps P host c c') :
    ConfigOk c' rt ∧ Installed c'.store mi n base b := by
  induction steps with
  | refl => exact ⟨hc, hi⟩
  | tail _ st ih =>
    obtain ⟨ok, ext⟩ := st.preservation hh ih.1
    exact ⟨ok, installed_extend ih.2 ext⟩

theorem after_invoke (hi : Installed s mi n base b) (hh : HostOk host) (hs : StoreOk s)
    (ok : InvokeOk s a vs) {c : Config H} (steps : Steps P host (invoke s a vs) c) :
    StoreOk c.store ∧ Installed c.store mi n base b := by
  obtain ⟨_, _, _, _, _, hc⟩ := invoke_ok hs ok
  obtain ⟨⟨_, ⟨ht, _⟩, _⟩, installed⟩ := preserves hh hc hi steps
  exact ⟨ht, installed⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
