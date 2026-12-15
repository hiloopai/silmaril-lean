module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Instance
import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Layout

/-! Successful allocation, for arbitrary additional definitions. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation

variable {H : Type} {s t : Store H} {mi : ModuleInst} {as : List Nat}
  {ws : Words.Table} {b : Bodies} {x : Extra}

private theorem lookup {base : Nat} {rest : List ExportInst}
    (h : mi.exports = Export.all.map (exported base) ++ rest) (e : Export) :
    Game.Accept.exportFunc? mi e.name = some (base + e.ordinal) := by
  unfold Game.Accept.exportFunc?
  rw [h]
  cases e <;> rfl

theorem allocated {refsT : List Ref} {refsE : List (List Ref)}
    (hn : ws.length + 10 ≤ 2^32) (ha : as.length = ws.length)
    (h : allocModule? s (assemble ws b x) (as.map .func) [] refsT refsE = some (t, mi)) :
    Allocated s t mi as ws b x := by
  obtain ⟨_, ts, xi, _, ht, hx, hm, hs⟩ := allocModule?_inv h
  have tys : mi.types = allocTypes (assemble ws b x).types := by rw [hm]
  have fns : mi.funcs = as ++ (List.range (10 + x.funcs.length)).map (s.funcs.length + ·) := by
    rw [hm, (functions_only as).1, count]
  have ms : mi.mems = [s.mems.length] := by
    rw [hm, (functions_only as).2.1]
    rfl
  have mems : t.mems = s.mems ++ [initialMemory x.maxPages] := by
    rw [hs]
    simp only [assemble, List.map_cons, List.map_nil, initialMemory, memory,
      Execution.Memory.pageSize, Fin.val_one, Nat.one_mul]
  have exps : (assemble ws b x).exports.mapM (allocExport? mi) = some mi.exports := by
    rw [hm]
    exact hx
  have fs : t.funcs = s.funcs ++ (ts.zip (assemble ws b x).funcs).map
      (fun p => (⟨p.1, mi, .wasm p.2⟩ : FuncInst H)) := by rw [hs]
  have localsAt {i : Nat} {fn : Func} {dt : DefType}
      (hf : (assemble ws b x).funcs[i]? = some fn) (hd : mi.types[fn.type.toNat]? = some dt) :
      t.funcs[s.funcs.length + i]? = some ⟨dt, mi, .wasm fn⟩ := by
    rw [fs, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    exact local_at mi ht hf (tys ▸ hd)
  have idx (e : Export) : mi.funcs[(e.idx ws.length).toNat]? = some (s.funcs.length + e.ordinal) := by
    rw [idx_eq e hn, fns, ← ha]
    exact index_at (by have := ordinal_lt e; omega)
  have ty (e : Export) : mi.types[(e.typeIdx ws.length).toNat]? = some e.defined := by
    rw [tys, type_at ws b x hn]
  obtain ⟨rest, _, hex⟩ := export_prefix idx exps
  exact ⟨⟨lookup hex, idx, ty, fun e => localsAt (func_at ws b x e) (ty e)⟩,
    ⟨_, fs.symm⟩, fns, tys, ms, mems, exps, @localsAt⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
