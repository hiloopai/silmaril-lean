module

import Silmaril.Wasm.Wax.Full.Decompile.Sections.Source.Thms

/-! Regression checks for the section contracts. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Sections.Tests

private def mixed (start : Wasm.FuncIdx) : Wasm.Module :=
  { types := [⟨[⟨true, [], .func ⟨[], []⟩⟩]⟩]
    imports := [⟨"m", "g", .global ⟨.var, .num (.int .i64)⟩⟩,
      ⟨"m", "f", .func ⟨0⟩⟩, ⟨"m", "heap", .memory ⟨.i32, ⟨1, none⟩⟩⟩]
    funcs := [Wasm.Func.mk ⟨0⟩ [] [.nop]]
    start := some start }

-- Both starts typecheck. Only the definition can carry the start attribute.
example : ∃ d, Convert.decompile (mixed ⟨1⟩) = .ok d := by
  apply admissible_iff.mpr
  have hv : Validation.ModuleValid (mixed ⟨1⟩) :=
    Validation.validate?_isSome_iff.mp (by with_unfolding_all rfl)
  refine ⟨⟨hv, rfl, ?_, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    cases hs
    exact Nat.le_refl 1
  · simp [mixed, TypeGroup, Signature]
  · simp [mixed, Importable, Numeric, Convert.memoryImports]
    rfl
  · simp [mixed]
  · simp [mixed, FunctionDecl]
    exact ⟨⟨[], []⟩, rfl, by simp [Signature]⟩
  · have hb : Stack.foldModule? (mixed ⟨1⟩) = some [[.node .nop 0 [] []]] := by
      with_unfolding_all rfl
    rw [hb]
    simp [Body]
    exact ⟨_, _, _, rfl⟩

example : Validation.ModuleValid (mixed ⟨0⟩) ∧
    ¬ ∃ d, Convert.decompile (mixed ⟨0⟩) = .ok d := by
  refine ⟨Validation.validate?_isSome_iff.mp (by with_unfolding_all rfl), ?_⟩
  rw [admissible_iff]
  exact fun h => Nat.not_succ_le_zero 0 (h.1.2.2.1 ⟨0⟩ rfl)

-- The same structural rejection transfers to every grammar encoding.
example (b : ByteArray) (he : Binary.Core.Encodes b.data.toList (mixed ⟨0⟩)) :
    ¬ ∃ d, Convert.decompileBytes b = .ok d := by
  have hl : Binary.Core.WithinLocalsLimit (mixed ⟨0⟩) := by
    simp [Binary.Core.WithinLocalsLimit, mixed, Wasm.Func.mk]
  rw [bytes_admissible_iff]
  rintro ⟨m, hm, hm', h⟩
  have eq := Option.some.inj ((Binary.Core.decode?_complete he hl).symm.trans
    (Binary.Core.decode?_complete hm hm'))
  subst m
  exact Nat.not_succ_le_zero 0 (h.1.2.2.1 ⟨0⟩ rfl)

end Silmaril.Wasm.Wax.Full.Decompile.Sections.Tests
