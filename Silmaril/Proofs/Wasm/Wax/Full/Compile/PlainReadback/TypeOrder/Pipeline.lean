module

public import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Defs
import Silmaril.Wasm.Wax.Full.Compile.PlainReadback.Thms
import Silmaril.Wasm.Wax.Full.Compile.Wat.Image.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Family
import Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder.Inverse

public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder

open Silmaril Silmaril.Wasm.Text.Core Silmaril.Wasm.Wax.Full Pipeline PlainReadback
open Silmaril.Wasm.Wax.Full.PlainReadback.TypeOrder

theorem compileWat {opts : Options} {src : ByteArray} {p : Module Loc}
    {t : Target.Text.Module} {s : String} {x : Formats.SExpEncoding.SExp}
    {xs : List Formats.SExpEncoding.SExp} {first : List FieldOut} {fs : List Field}
    (hf : frontEnd opts src = .ok p) (hc : openConds p = [])
    (hl : Lower.lowerModule p (moduleOptions opts) = .ok t)
    (hr : (Resolve.module_ (resolveOptions opts) t).toOption.map (·.payload) = some (payload fs))
    (hw : Wat.renderModule .plain t = .ok s) (hx : Wat.coreReading s = some x)
    (he : Fields x xs first (outputs fs)) (hd : Domain fs) : Readback opts src fs := by
  obtain ⟨o, ho, hp⟩ := Option.map_eq_some_iff.mp hr
  have hr' : Resolve.module_ (resolveOptions opts) t = .ok o := by
    cases h : Resolve.module_ (resolveOptions opts) t <;> simp_all only [Except.toOption, reduceCtorEq,
      Option.some.injEq]
  have hw' : Pipeline.compileWat opts .plain src = .ok s := by
    unfold Pipeline.compileWat toWat
    simp only [hf, hc, hl, hw, Except.mapError, bind, Except.bind, List.isEmpty_nil, ↓reduceIte]
  have hs := supported (m := assemble (outputs fs)) ⟨_, _, _, he, rfl⟩
  have hm : (assemble (outputs fs)).types = (textOrder fs).map funcRec := by rw [assembled]
  exact ⟨_, _, o, _, _, _, hf, hl, hr', hw', Option.bind_eq_some_iff.mpr ⟨x, hx, hs⟩,
    ⟨x, Wat.coreReading_sound hx, Wasm.Binaryen.Toolkit.Wat.parseSupported?_sound hs⟩,
    hp.symm ▸ agreement hd, tables hd, rfl, hm, rfl, roundTrip (tables hd) hm⟩

end Silmaril.Proofs.Wasm.Wax.Full.Compile.PlainReadback.TypeOrder
