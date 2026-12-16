module

public import Silmaril.Machine.FieldSelection.Example.Defs
public import Silmaril.Machine.FieldSelection.DAG.Thms
public import Silmaril.Machine.FieldSelection.RTL.Thms

public section
namespace Silmaril.Machine.FieldSelection.Example

theorem llvm_recovers : llvm.recover? = some llvmRecipe :=
  llvmRecipe.recover_select

theorem gcc_recovers : gcc.recover? = some gccRecipe :=
  gccRecipe.recover_expand

/-- Compare the two traces after projecting their different register files.
Only the pointer and, on the live edge, the four field bytes must agree. -/
theorem agree (i k : Input) (n : Nat) (hp : i.di 2 = k.di 99)
    (bytes : i.di 2 ≠ 0 → ∀ j < 4,
      k.mem.readByte? ((i.di 2).toNat + 8 + j) = i.mem.readByte? ((i.di 2).toNat + 8 + j)) :
    llvm.observe i n = gcc.observe k n := by
  rw [DAG.Plan.observe_recovered llvm_recovers, RTL.Plan.observe_recovered gcc_recovers,
    ← Getter.frame llvmRecipe.getter i k.mem n bytes]
  exact Getter.run_congr n hp rfl rfl rfl

end Silmaril.Machine.FieldSelection.Example
