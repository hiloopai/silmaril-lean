module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! Closed type prefix of the Core allocator. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation

private def addGroup (ds : List DefType) (rt : RecType) : List DefType :=
  ds ++ (rolldt ds.length (liftRec rt)).map (·.substAll (ds.map .dt))

private theorem fold_prefix (xs : List RecType) (ds : List DefType) :
    ds <+: xs.foldl addGroup ds := by
  induction xs generalizing ds with
  | nil => exact List.prefix_refl ds
  | cons x xs ih => exact (List.prefix_append ..).trans (ih (addGroup ds x))

private theorem add_export (ds : List DefType) (e : Export) :
    addGroup ds e.recType = ds ++ [e.defined] := by cases e <;> rfl

theorem types_prefix (ws : Words.Table) (b : Bodies) (x : Extra) :
    ws.map (·.sig.defined) ++
        [Export.reset.defined, Export.push.defined, Export.append.defined, Export.peek.defined]
      <+: allocTypes (assemble ws b x).types := by
  change _ <+: (Words.types ws ++ abiTypes ++ x.types).foldl addGroup []
  have hw : (Words.types ws).foldl addGroup [] = ws.map (·.sig.defined) := Words.allocTypes_eq ws
  simp only [List.foldl_append, hw, abiTypes, List.foldl_cons,
    List.foldl_nil, add_export, List.append_assoc, List.singleton_append]
  exact fold_prefix _ _

theorem ordinal_lt (e : Export) : e.ordinal < 10 := by cases e <;> decide
theorem offset_lt (e : Export) : e.typeOffset < 4 := by cases e <;> decide

theorem idx_eq (e : Export) {n : Nat} (hn : n + 10 ≤ 2^32) :
    (e.idx n).toNat = n + e.ordinal :=
  Nat.mod_eq_of_lt (by have := ordinal_lt e; omega)

theorem typeIdx_eq (e : Export) {n : Nat} (hn : n + 10 ≤ 2^32) :
    (e.typeIdx n).toNat = n + e.typeOffset :=
  Nat.mod_eq_of_lt (by have := offset_lt e; omega)

theorem type_at (ws : Words.Table) (b : Bodies) (x : Extra) (hn : ws.length + 10 ≤ 2^32)
    (e : Export) :
    (allocTypes (assemble ws b x).types)[(e.typeIdx ws.length).toNat]? = some e.defined := by
  obtain ⟨rest, eq⟩ := types_prefix ws b x
  rw [typeIdx_eq e hn, ← eq, List.append_assoc, List.getElem?_append_right (by simp)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  cases e <;> rfl

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
