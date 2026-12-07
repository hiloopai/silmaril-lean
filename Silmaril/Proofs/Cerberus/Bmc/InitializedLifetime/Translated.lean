module

public import Silmaril.Cerberus.Bmc.InitializedLifetime.Translated.Defs

public section

namespace Silmaril.Cerberus.Bmc.InitializedLifetime.Translated.Proofs

open InitializedPointers

variable {v : Valuation} {globalAlloc localAlloc : Int}

theorem operands (h : Producers v globalAlloc localAlloc) :
    v.pointer .weakBind = some ⟨globalAlloc, v.base .globalBase⟩ ∧
      v.pointer .localBind = some ⟨localAlloc, v.base .localBase⟩ :=
  ⟨h.bindWeak.trans (h.installGlobal.trans h.globalCreate), h.localCreate⟩

theorem pair_of_distinct (h : Producers v globalAlloc localAlloc) (distinct : globalAlloc ≠ localAlloc)
    {head kill : ObjectFields} (loadEval : v.pointer .weakBind = some head)
    (killEval : v.pointer .localBind = some kill) :
    head.provenance ≠ kill.provenance ∧ pair 5 v.facts head kill = true := by
  have origins := operands h
  have headEq := Option.some.inj (loadEval.symm.trans origins.1)
  have killEq := Option.some.inj (killEval.symm.trans origins.2)
  subst head
  subst kill
  have disjoint : singletonIntersects ⟨globalAlloc, v.base .globalBase⟩ ⟨localAlloc, v.base .localBase⟩ = false := by
    simp [singletonIntersects, distinct]
  exact ⟨distinct, by simp [pair, disjoint]⟩

end Silmaril.Cerberus.Bmc.InitializedLifetime.Translated.Proofs
