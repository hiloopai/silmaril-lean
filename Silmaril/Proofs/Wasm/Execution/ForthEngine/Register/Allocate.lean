module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Thms
public import Silmaril.Wasm.Execution.Core.Instantiation
import Silmaril.Wasm.Execution.Core.Soundness.InstantiationAlloc

/-! # Derive the private table address and its initial contents from Core allocation -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
open Core Validation

variable {H : Type} {s s' : Store H} {m : Wasm.Module} {mi : ModuleInst}
  {n : Nat} {imps : List ExternAddr} {g : List Val} {e : List (List Ref)}

theorem allocated (fits : n < 2 ^ 32) (imports : (ExternAddr.funcs imps).length = n)
    (none : ExternAddr.tables imps = []) (decl : m.tables = [table n])
    (alloc : allocModule? s m imps g [.null] e = some (s', mi)) :
    Rep s' mi n false ∧ address mi = s.tables.length ∧ mi.funcs.take n = ExternAddr.funcs imps := by
  obtain ⟨_, _, _, _, _, _, inst, stores⟩ := allocModule?_inv alloc
  have addr : mi.tables = [s.tables.length] := by rw [inst]; simp [none, decl]
  have funcs : mi.funcs = ExternAddr.funcs imps ++ (List.range m.funcs.length).map (s.funcs.length + ·) := by
    rw [inst]
  have len : (table n).type.limits.min.val = n := Nat.mod_eq_of_lt (by omega)
  have tabs : s'.tables = s.tables ++ [contents mi n false] := by
    rw [stores, decl]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left, len]
    rfl
  have atAddr : address mi = s.tables.length := by simp [address, addr]
  refine ⟨⟨fits, by simp [funcs, imports], by simp [addr, atAddr], ?_⟩, atAddr, ?_⟩
  · simp [tabs, atAddr]
  · simp [funcs, ← imports]

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
