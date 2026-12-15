module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Module.Layout

/-! Constructive allocation of the declared function and export indices. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Validation

variable {H : Type} {ws : Words.Table} {b : Bodies} {x : Extra}

/-- Additional groups may be recursive. The extension provides only the
bounds on its own function types and exports. -/
theorem allocation_exists (s : Store H) {as : List Nat} (refsT : List Ref) (refsE : List (List Ref))
    (hn : ws.length + 10 ≤ 2^32) (ha : as.length = ws.length)
    (hfn : ∀ f ∈ x.funcs, ∃ d, (allocTypes (assemble ws b x).types)[f.type.toNat]? = some d)
    (hex : ∀ e ∈ x.exports, ∃ i : FuncIdx,
      e.index = .func i ∧ i.toNat < ws.length + (10 + x.funcs.length)) :
    ∃ t mi, allocModule? s (assemble ws b x) (as.map .func) [] refsT refsE = some (t, mi) := by
  let m := assemble ws b x
  obtain ⟨ts, ht⟩ := mapM_total m.funcs (fun f => (allocTypes m.types)[f.type.toNat]?) (by
    intro f hf
    rcases List.mem_append.mp hf with he | he
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp he
      exact ⟨_, type_at ws b x hn e⟩
    · exact hfn f he)
  have ex (mi : ModuleInst) (he : mi.funcs.length = ws.length + (10 + x.funcs.length)) :
      ∃ es, m.exports.mapM (allocExport? mi) = some es := by
    apply mapM_total
    intro e he'
    have ok : ∃ i : FuncIdx, e.index = .func i ∧ i.toNat < mi.funcs.length := by
      rw [he]
      rcases List.mem_append.mp he' with el | er
      · obtain ⟨a, _, rfl⟩ := List.mem_map.mp el
        refine ⟨_, rfl, ?_⟩
        rw [idx_eq a hn]
        have := ordinal_lt a
        omega
      · exact hex e er
    obtain ⟨i, eq, hi⟩ := ok
    exact ⟨⟨e.name, .func mi.funcs[i.toNat]⟩,
      by simp [allocExport?, eq, List.getElem?_eq_getElem hi]⟩
  change ∃ t mi, allocModule? s m _ _ _ _ = some (t, mi)
  unfold allocModule?
  simp only [show m.tags = [] from rfl, List.mapM_nil, ht, Option.bind_eq_bind, Option.bind_some,
    Option.pure_def]
  generalize hmi : ({tags := _, globals := _, mems := _, tables := _, funcs := _} : ModuleInst) = mi
  obtain ⟨es, hxs⟩ := ex mi (by
    rw [← hmi]
    simp only [(functions_only as).1, List.length_append, List.length_map, List.length_range,
      ha, show m.funcs.length = 10 + x.funcs.length from count ws b x])
  rw [hxs]
  exact ⟨_, _, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
