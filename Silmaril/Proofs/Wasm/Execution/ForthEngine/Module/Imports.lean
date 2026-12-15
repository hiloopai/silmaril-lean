module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Defs
public import Silmaril.Wasm.Execution.Core.Instantiation
import Silmaril.Wasm.Execution.ForthEngine.Words.Thms

/-! Validation closes exactly the function types of the leading word imports. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation

private theorem import_types {ws : Words.Table} {b : Bodies} {x : Extra} {ts : List CExternType}
    (hn : ws.length + 10 ≤ 2^32)
    (h : List.Forall₂ (ImportOk { types := allocTypes (assemble ws b x).types })
      (Words.imports ws) ts) :
    ts = ws.map (fun d => .func d.sig.defined) := by
  have len := h.length_eq
  rw [Words.imports_length] at len
  apply List.ext_getElem (by simp [len])
  intro i hi hj
  have hw : i < ws.length := by omega
  let d := ws[i]
  have hd : ws[i]? = some d := List.getElem?_eq_getElem hw
  have im := Words.imports_getElem? 0 hd
  simp only [Nat.zero_add] at im
  obtain ⟨hl, him⟩ := List.getElem?_eq_some_iff.mp im
  have hc := (h.get hl hi).1
  rw [List.get_eq_getElem, him] at hc
  change ((allocTypes (assemble ws b x).types)[(Words.typeIdx i).toNat]?).map
    CExternType.func = some ts[i] at hc
  have hy : (Words.typeIdx i).toNat = i := Nat.mod_eq_of_lt (by omega)
  have ht := Words.allocTypes_getElem? [] (abiTypes ++ x.types) hd
  simp only [List.nil_append, show allocTypes [] = [] from rfl, List.length_nil, Nat.zero_add,
    ← List.append_assoc] at ht
  change (allocTypes (assemble ws b x).types)[i]? = some d.sig.defined at ht
  rw [hy, ht] at hc
  rw [List.getElem_map]
  exact (Option.some.inj hc).symm

theorem imports_eq {ws : Words.Table} {b : Bodies} {x : Extra} {mt : CModuleType}
    (hn : ws.length + 10 ≤ 2^32) (h : ModuleOk (assemble ws b x) mt) :
    mt.imports = ws.map (fun d => .func d.sig.defined) := by
  cases h with
  | mk ht hi _ _ _ _ _ _ _ _ _ _ _ _ =>
    rw [← allocTypes_eq ht] at hi
    exact import_types hn hi

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
