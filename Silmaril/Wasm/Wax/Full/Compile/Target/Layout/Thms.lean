module

public import Silmaril.Wasm.Wax.Full.Compile.Target.Layout.Defs

public section

/-! # Index spaces: properties -/

namespace Silmaril.Wasm.Wax.Full.Target

/-- The function import count is the number of imported function types. -/
theorem Module.importCount_func (m : Module) :
    m.importCount .func = m.funcImportTypes.length := by
  simp only [importCount, funcImportTypes, ← List.countP_eq_length_filter,
    List.length_filterMap_eq_countP]
  congr 1; funext i; cases i.desc <;> rfl

/-- The writer's count of imported functions is the function space's import count. -/
theorem Module.numFuncImports_eq_importCount (m : Module) :
    m.numFuncImports = m.importCount .func := by
  simp only [numFuncImports, importCount, flatImports]
  congr 2; funext i; cases i.desc <;> rfl

/-- Defined functions follow the imported ones in the function space. -/
theorem Module.funcTypes_drop (m : Module) :
    m.funcTypes.drop (m.importCount .func) = m.functions := by
  rw [importCount_func, funcTypes, List.drop_left]

end Silmaril.Wasm.Wax.Full.Target
