module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlainLower.Thms
public import Silmaril.Wasm.Wax.Full.Decompile.PipelineBytes.Thms
public import Silmaril.Wasm.Validation.Check.Validate

@[expose] public section

/-! # Proofs: production validation, decompile and pipeline closure of `memPlainMod mt`

* `validate_memPlain`: production `Validation.validate?` accepts `memPlainMod mt` under
  `mt.Valid`. The only branch on the limits is the memory check `memCheck`, which is
  `decide mt.Valid`; the rest is closed by kernel evaluation.
* `decompile_memPlain`: with validation discharged, production `Convert.decompile` reduces to
  the memory block, which is `memField_memPlainMod`.
* `pipeline_memPlain`: the decompile equation composed with `render_parse_compile_memPlain`. -/

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile
open Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain

theorem validate_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Silmaril.Wasm.Validation.validate? (memPlainMod mt) = some ⟨[], []⟩ := by
  have hm : Silmaril.Wasm.Validation.memCheck mt = true := by
    simp [Silmaril.Wasm.Validation.memCheck, Silmaril.Wasm.Validation.memTypeCheck]
    exact hv
  simp [Silmaril.Wasm.Validation.validate?, Silmaril.Wasm.Validation.checkModule?, memPlainMod,
    Silmaril.Wasm.Validation.defaultCheckers, hm]
  with_unfolding_all rfl

theorem ofModule_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    ∃ v, Input.ofModule (memPlainMod mt) = .ok v := by
  unfold Input.ofModule
  split
  · exact ⟨_, rfl⟩
  · rename_i h; rw [validate_memPlain mt hv] at h; cases h

theorem decompile_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    Convert.decompile (memPlainMod mt) = .ok [memPlainTarget mt] := by
  obtain ⟨v, hI⟩ := ofModule_memPlain mt hv
  unfold Convert.decompile
  rw [hI]
  have hf : Stack.foldModule? (memPlainMod mt) = some [] := by with_unfolding_all rfl
  have he : Convert.loweredExports (memPlainMod mt) 0 0 = [] := by with_unfolding_all rfl
  have h1 : (memPlainMod mt).memories = [mt] := rfl
  have h2 : (memPlainMod mt).importedFunctions = [] := rfl
  have h3 : (memPlainMod mt).imports = [] := rfl
  have h4 : (memPlainMod mt).exports = [] := rfl
  have h5 : (memPlainMod mt).start = none := rfl
  have h6 : (memPlainMod mt).types = [] := rfl
  have h7 : (memPlainMod mt).globals = [] := rfl
  have h8 : (memPlainMod mt).funcs = [] := rfl
  have h9 : (memPlainMod mt).tables = [] := rfl
  have h10 : (memPlainMod mt).data = [] := rfl
  have h11 : (memPlainMod mt).elems = [] := rfl
  have h12 : (memPlainMod mt).tags = [] := rfl
  simp [hf, he, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, memField_memPlainMod]
  rfl

theorem pipeline_memPlain (mt : Silmaril.Wasm.MemoryType) (hv : mt.Valid) :
    RoundTrip.pipeline (memPlainMod mt) = .ok (memPlainMod mt) := by
  obtain ⟨s, p, hr, hs, hc⟩ := render_parse_compile_memPlain mt hv
  simp [RoundTrip.pipeline, RoundTrip.sourcePrefix, decompile_memPlain mt hv, hr, hs, hc,
    Except.mapError, bind, Except.bind]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.Param.MemPlainRoundTrip
