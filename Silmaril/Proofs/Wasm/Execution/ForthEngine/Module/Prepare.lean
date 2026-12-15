module

public import Silmaril.Wasm.Execution.ForthEngine.Module.Instance
import Silmaril.Wasm.Execution.Core.Inversion.Thms

/-! Direct mode has no segment or start code to execute. -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Module.Proofs

open Core Numerics Validation

variable {H : Type} {s : Store H} {P : Profile} {host : HostSemantics H}
  {ws : Words.Table} {b : Bodies} {pages : Option Nat} {as : List ExternAddr} {r : Entry.Ready H}

theorem ready_direct_iff :
    Entry.ReadyAfter P host ⟨s, assemble ws b {maxPages := pages}, as⟩ r ↔
      (∃ mt, ModuleOk (assemble ws b {maxPages := pages}) mt ∧
        List.Forall₂ (ExternAddrOk s) as mt.imports) ∧
      allocModule? s (assemble ws b {maxPages := pages}) as [] [] [] = some (r.store, r.instance_) := by
  let m := assemble ws b {maxPages := pages}
  constructor
  · rintro ⟨src, dst, inst, ⟨steps, _⟩, rfl⟩
    change Instantiate P host s m as src at inst
    obtain ⟨⟨xtE, xtI, hv, hi⟩, _, s₁, s₂, s₃, s₄, f₁, f₂, f₃, gs, ts, es, mi,
      hg, ht, he, ha, eq⟩ := inst
    change EvalGlobals _ _ _ _ [] [] _ _ _ at hg
    change EvalExprs _ _ _ _ [] _ _ _ at ht
    change EvalExprss _ _ _ _ [] _ _ _ at he
    cases hg; cases ht; cases he
    change src = ⟨s₄, {module := mi}, []⟩ at eq
    subst src
    rcases Relation.ReflTransGen.cases_head steps with rfl | ⟨_, st, _⟩
    · exact ⟨⟨_, hv, hi⟩, ha⟩
    · exact (Step.result_stuck (.values []) st).elim
  · rintro ⟨⟨⟨xtI, xtE⟩, hv, hi⟩, ha⟩
    let c : Config H := ⟨r.store, {module := r.instance_}, []⟩
    refine ⟨c, c, ?_, ⟨.refl, rfl⟩, rfl⟩
    change Instantiate P host s m as c
    refine ⟨⟨_, _, hv, hi⟩, ?_, ?_⟩
    · simp [m, assemble]
    · exact ⟨_, _, _, _, _, _, _, _, _, _, _, .nil, .nil, .nil, ha, rfl⟩

end Silmaril.Wasm.Execution.ForthEngine.Module.Proofs
