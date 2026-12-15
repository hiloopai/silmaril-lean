module

import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! # Rejections, shifted indices and multi-value order -/

namespace Silmaril.Wasm.Execution.ForthEngine.Words

private def divmod : Descriptor := ⟨"/mod", "integer", "divide", ⟨2, 2⟩⟩
private def put : Descriptor := ⟨"put", "streams", "write", ⟨1, 0⟩⟩

example : check [] = .ok () := rfl
example : check [divmod, put] = .ok () := by
  simp only [check, List.map_cons, List.map_nil, Descriptor.key, String.toLower, String.map_eq_internal]; rfl
example : check [put] ["PUT"] = .error .reservedName := by
  simp only [check, List.map_cons, List.map_nil, Descriptor.key, String.toLower, String.map_eq_internal]; rfl
example : check [put, { divmod with name := "PUT" }] = .error .duplicateName := by
  simp only [check, List.map_cons, List.map_nil, Descriptor.key, String.toLower, String.map_eq_internal]; rfl
example : check [put, { put with name := "emit" }] = .error .duplicateImport := by
  simp only [check, List.map_cons, List.map_nil, Descriptor.key, String.toLower, String.map_eq_internal]; rfl
example : check [{ put with name := "two words" }] = .error .invalidName := rfl
example : check [put] [] (2 ^ 32 - 1) = .error .indexOverflow := rfl
example : check [{ put with sig := ⟨2 ^ 32, 0⟩ }] = .error .arityOverflow := rfl

example : imports [divmod, put] 9 =
    [⟨"integer", "divide", .func ⟨9⟩⟩, ⟨"streams", "write", .func ⟨10⟩⟩] := rfl

open Core

example : operands [11, 13, 17] = [.i32 17, .i32 13, .i32 11] := rfl

private def provider : ModuleInst where
  exports := [⟨"divide", .func 0⟩]

private def dict : Dictionary := fun key => if key = "integer" then some provider else none

private def store : Store Nat where
  funcs := [⟨divmod.sig.defined, {}, .wasm ⟨⟨0⟩, [], [.unreachable]⟩⟩]

example : resolveAll? store dict [divmod] = some [0] := by decide +kernel
example : resolveAll? store dict [divmod, put] = none := by decide +kernel
example : resolve? store dict { divmod with exportName := "Divide" } = none := by decide +kernel
example : resolve? store dict { divmod with sig := ⟨2, 1⟩ } = none := by decide +kernel
example : resolve? ({} : Store Nat) dict divmod = none := by decide +kernel
example : resolve? ({ funcs := [⟨divmod.sig.defined, {}, .host 3⟩] } : Store Nat)
    dict divmod = none := by decide +kernel

end Silmaril.Wasm.Execution.ForthEngine.Words
