module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Limits.Defs
public import Silmaril.Wasm.Execution.ForthEngine.Module.Build.Ready

/-! Store extension preserves the address width and declared maximum. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
open Core

private theorem memory_max {cap : Option Nat} (h : cap.getD 65536 ≤ 65536) :
    (memory cap).limits.max.map Fin.val = cap := by
  cases cap with
  | none => rfl
  | some k =>
    change k ≤ 65536 at h
    change some (k % 2^64) = some k
    rw [Nat.mod_eq_of_lt (by omega)]

private theorem limit {mi : MemInst} {cap : Option Nat} (h : cap.getD 65536 ≤ 65536)
    (ok : MemInstOk mi) (ext : ExtendMem (initialMemory cap) mi) : PageLimit mi cap := by
  have addr : mi.type.address = .i32 := ext.1.symm
  have hm : mi.type.limits.max.map Fin.val = cap := by
    rw [← ext.2.1]
    exact memory_max h
  have pages : mi.pages = mi.type.limits.min.val := by
    rw [MemInst.pages, ok.2, Nat.mul_div_cancel _ (by decide : 0 < Execution.Memory.pageSize)]
  refine ⟨addr, hm, ?_, ?_⟩
  · rw [pages]
    exact ext.2.2.1
  · have valid : mi.type.limits.Valid 65536 := by
      have hv := ok.1
      unfold Validation.MemTypeOk MemoryType.Valid at hv
      rw [addr] at hv
      exact hv
    rw [pages, ← hm]
    cases hv : mi.type.limits.max with
    | none => exact valid.min_le
    | some max => exact (valid.max_bounds hv).1

theorem allocated_limit {H : Type} {s t u : Store H} {inst : ModuleInst} {as : List Nat}
    {ws : Words.Table} {fs : Bodies} {x : Extra} (al : Allocated s t inst as ws fs x)
    (hw : x.maxPages.getD 65536 ≤ 65536) (ok : StoreOk u) (ext : Extend t u) :
    ∃ mi, inst.mems = [s.mems.length] ∧ u.mems[s.mems.length]? = some mi ∧ PageLimit mi x.maxPages := by
  obtain ⟨mi, hmi, he⟩ := ext.mems.get al.memAt
  exact ⟨mi, al.memories, hmi, limit hw (ok.mems mi (List.mem_of_getElem? hmi)) he⟩

theorem limit_of_extend {H : Type} {P : Numerics.Profile} {host : HostSemantics H} {s t : Store H}
    {as : List Nat} {v : Entry.Ready H} {b : Bounds} {ws : Words.Table} {reg : Bool}
    {cap : Option Nat} {m : Wasm.Module} (hb : build b ws reg cap = .ok m)
    (hv : Entry.ReadyAfter P host ⟨s, m, as.map .func⟩ v)
    (ok : StoreOk t) (ext : Extend v.store t) :
    ∃ mi, v.instance_.mems = [s.mems.length] ∧ t.mems[s.mems.length]? = some mi ∧ PageLimit mi cap := by
  have al := Module.ready_allocated hb hv
  have h := (Module.checkConfig_iff.mp (Module.build_iff.mp hb).1).2.1.2
  have maxEq : (extra ws.length reg cap).maxPages = cap := by cases reg <;> rfl
  simpa only [maxEq] using allocated_limit al (by rwa [maxEq]) ok ext

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
