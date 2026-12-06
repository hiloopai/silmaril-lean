module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Producer.Projection.Scoped.Defs

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped

open CoreAdapter Continuation Preexec.ActionMap.Writes

theorem finalRolesProof {p fuel source} {a : Inputs} {o : Result p fuel source} (h : Origin a o)
    {i j : Nat} (hi : a.globalEmit (Stage.path .create) = some i) (hj : a.globalEmit (Stage.path .store) = some j)
    : roles o.finalMap i = some ⟨i,-1⟩ ∧ roles o.finalMap j = some ⟨j,0⟩ ∧
    ∀ id ∈ o.reader.ids, roles o.finalMap id = some ⟨id,0⟩ := by
  obtain ⟨i',j',hi',hj',di,dj,_⟩ := h.rawInput
  have ei := Option.some.inj (hi'.symm.trans hi)
  have ej := Option.some.inj (hj'.symm.trans hj)
  subst i'; subst j'
  obtain ⟨actualSeed,initActual,replayActual⟩ := h.mapReplay
  have different : i ≠ j := by
    intro eq
    simp [GlobalScalarInit.MapWrites.initializer,hi,hj,eq] at initActual
  have evalIds : o.evaluated.actions.map Prod.fst = o.reader.ids := by rw [Output.ids,o.readerActions]
  obtain ⟨init,post,initEq,replayEq,cRole,sRole,rRole⟩ := MapWrites.scoped_bindings _ (-1) 0 i j hi hj different
    o.scope fuel [] source o.evaluated o.tree o.cache o.eval_eq o.resolve_eq h.derivedCache h.distinct
    (evalIds.symm ▸ di) (evalIds.symm ▸ dj)
  have ie := Option.some.inj (initEq.symm.trans initActual)
  subst init
  have me := Option.some.inj (replayEq.symm.trans replayActual)
  subst post
  exact ⟨cRole,sRole,by simpa only [evalIds] using rRole⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Producer.Scoped
