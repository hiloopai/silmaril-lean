module

public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.InlineExports.Defs
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Lower
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports.Resolve
import Silmaril.Wasm.Wax.Full.Compile.Bridge.Module.Thms

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.InlineExports

public theorem resolved {p : Module Loc} {t : Target.Text.Module} {o : Target.Output}
    (hp : PlainInlineI32 p) (hl : Lower.lowerModule p = .ok t)
    (hr : Resolve.module_ {} t = .ok o) : GlobalOrder o.payload.exports :=
  resolve (lower hp hl) hr

-- The bridge inverse gives the export list in order and rules out index wrapping.
private theorem projected {t : Target.Module} {m : Wasm.Module} {l : Bridge.Layout}
    (h : Bridge.toCoreModule t = .ok (m, l)) :
    t.exports = m.exports.map Bridge.toTargetExport := by
  have ht := Bridge.toTargetModule_toCoreModule h
  unfold Bridge.toTargetModule at ht
  repeat' obtain ⟨_, _, ht⟩ := bindOk ht
  cases ht
  rfl

public theorem compileCore {p : Module Loc} {m : Wasm.Module}
    (hp : PlainInlineI32 p) (h : RoundTrip.compileCore p = .ok m) :
    m.exports.Pairwise fun a b => ∀ i j : Wasm.GlobalIdx,
      a.index = .global i → b.index = .global j → i.toNat ≤ j.toNat := by
  unfold RoundTrip.compileCore at h
  obtain ⟨t, hl, h⟩ := bindOk h
  obtain ⟨o, hr, h⟩ := bindOk h
  have ho := resolved hp hl hr
  cases hc : Bridge.toCoreModule o.payload with
  | error => rw [hc] at h; contradiction
  | ok x =>
    obtain ⟨w, l⟩ := x
    rw [hc] at h
    cases h
    rw [GlobalOrder, projected hc, List.pairwise_map] at ho
    apply ho.imp
    intro a b hab i j ha hb
    simp only [Bridge.toTargetExport, ha, hb] at hab
    exact hab trivial trivial

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.InlineExports
