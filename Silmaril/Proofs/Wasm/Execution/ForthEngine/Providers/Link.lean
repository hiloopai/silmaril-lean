module

public import Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes
public import Silmaril.Wasm.Execution.ForthEngine.Providers.Instance
public import Silmaril.Wasm.Execution.Core.Entry.Defs
public import Silmaril.Wasm.Binary.Core.Decode
import Silmaril.Wasm.Validation.Check.Validate
import Silmaril.Wasm.Verify.Kernel.Defs

/-! Validation and linking of the two arithmetic providers. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs

open Core Numerics Validation

variable {H : Type}

theorem decode_eq (sx : Signedness) : Binary.Core.decode? (bytes sx) = some (module sx) := by
  cases sx <;> kernel_rfl

theorem valid (sx : Signedness) : ModuleOk (module sx) moduleType := by
  apply validate?_sound
  cases sx <;> kernel_rfl

private theorem alloc (sx : Signedness) (s : Store H) :
    allocModule? s (module sx) [] [] [] [] =
      some (store sx s, modInst s.funcs.length) := by
  let fn : Word → FuncInst H := fun w => w.instance_ sx s.funcs.length
  have h : allocModule? s (module sx) [] [] [] [] = some
      ({s with funcs := (((s.funcs ++ [fn .limit]) ++ [fn .assert]) ++ [fn .divmod]) ++ [fn .quot]},
        modInst s.funcs.length) := rfl
  simp only [List.append_assoc] at h
  exact h

theorem instantiate (P : Profile) (host : HostSemantics H) (sx : Signedness) (s : Store H) :
    Instantiate P host s (module sx) [] ⟨store sx s, {module := modInst s.funcs.length}, []⟩ := by
  refine ⟨⟨_, _, valid sx, .nil⟩, ?_, ?_⟩
  · simp [module]
  · exact ⟨_, _, _, _, _, _, _, _, _, _, _, .nil, .nil, .nil, alloc sx s, rfl⟩

theorem installed (sx : Signedness) (s : Store H) : Installed sx (store sx s) s.funcs.length := by
  intro w
  cases w <;> simp [store, words, Word.index]

theorem installed_of_prefix {sx : Signedness} {s t : Store H} {base : Nat}
    (hi : Installed sx s base) (hp : s.funcs <+: t.funcs) : Installed sx t base := by
  obtain ⟨tail, h⟩ := hp
  intro w
  rw [← h, List.getElem?_append_left (List.getElem?_eq_some_iff.mp (hi w)).1, hi w]

theorem export_eq (base : Nat) (w : Word) :
    Game.Accept.exportFunc? (modInst base) w.descriptor.exportName = some (base + w.index) := by
  cases w <;> rfl

end Silmaril.Wasm.Execution.ForthEngine.Providers.Proofs
