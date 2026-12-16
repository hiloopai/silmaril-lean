module

public import Silmaril.Wasm.Execution.ForthEngine.Register.State.Defs

/-! # Lookup and replacement in the private table -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Register.Proofs

open Core

variable {H : Type} {s : Store H} {mi : ModuleInst} {n i a : Nat} {b : Bool} {f : Frame}

theorem put_same {ti : TableInst} (h : s.tables[a]? = some ti) : s.setTable a ti = s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
  simp only [Store.setTable, List.set_getElem_self hi]

theorem put_twice (ti ti' : TableInst) : (s.setTable a ti).setTable a ti' = s.setTable a ti' := by
  simp [Store.setTable, List.set_set]

theorem put_table (hm : mi.tables[0]? = some (address mi)) (hs : address mi < s.tables.length)
    (hf : f.module = mi) (ti : TableInst) :
    (s.setTable (address mi) ti).table? f ⟨0⟩ = some (address mi, ti) := by
  simp [Store.table?, show (⟨0⟩ : TableIdx).toNat = 0 from rfl, hf, hm, Store.setTable, List.getElem?_set_self hs]

theorem get_table (h : Rep s mi n b) (hf : f.module = mi) :
    s.table? f ⟨0⟩ = some (address mi, contents mi n b) := by
  simp [Store.table?, show (⟨0⟩ : TableIdx).toNat = 0 from rfl, hf, h.localTable, h.lookup]

theorem get_slot (hi : i < n) (ha : mi.funcs[i]? = some a) :
    (contents mi n b).refs[i]? = some (if b then .func a else .null) := by
  cases b <;> simp [contents, hi, ha]

theorem count (h : n ≤ mi.funcs.length) : (contents mi n b).refs.length = n := by
  cases b <;> simp [contents, h]

theorem install (h : Rep s mi n b) : Rep (installed s mi n) mi n true := by
  refine ⟨h.fits, h.imports, h.localTable, ?_⟩
  exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp h.lookup).1

theorem untouched (hd : a ≠ address mi) : (installed s mi n).tables[a]? = s.tables[a]? := by
  simp [installed, Store.setTable, Ne.symm hd]

end Silmaril.Wasm.Execution.ForthEngine.Register.Proofs
