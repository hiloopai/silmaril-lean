module

public import Silmaril.Wasm.Component.ForthVM.Wrapper.Defs
public import Silmaril.Wasm.Component.ForthVM.Wrapper.Emit
public import Silmaril.Wasm.Component.Conformance.ToRef.Defs
public import Silmaril.Wasm.Component.Binary.Thms

/-! # Agreement of the binary shell with the reference component -/

public section
namespace Silmaril.Wasm.ForthVMComponent.Wrapper.Proofs
open Component Component.Conformance

theorem canEncode {core : ByteArray} (h : core.size < 2 ^ 32) : (encode? core).isSome := by
  have len : core.data.toList.length < 2 ^ 32 := by rw [Array.length_toList]; exact h
  have hs : ∃ xs, Binary.Encode.section_ (.coreModule core) = some xs := by
    simp only [Binary.Encode.section_, Silmaril.Parse.ByteParse.Enc.sized,
      Silmaril.Parse.ByteParse.Enc.u32, ite_eq_left len]
    exact ⟨_, rfl⟩
  obtain ⟨xs, hs⟩ := hs
  have suffix : (Binary.Encode.sections shell).isSome := by decide +kernel
  obtain ⟨ys, hy⟩ := Option.isSome_iff_exists.mp suffix
  simp only [encode?, Binary.encode, Binary.Encode.ast, ast, Binary.Encode.sections, hs, hy]
  rfl

theorem decode {core bytes : ByteArray} {m : Wasm.Module}
    (hm : Wasm.Binary.Core.decode? core = some m) (hb : encode? core = some bytes) :
    decodeRef bytes = .ok (simple m).toRef := by
  rw [decodeRef, Component.Binary.parse_encode hb]
  simp only [toRef, ast, ToRef.ast, ToRef.sections, ToRef.section_, ToRef.coreModule, hm]
  rfl

end Silmaril.Wasm.ForthVMComponent.Wrapper.Proofs
