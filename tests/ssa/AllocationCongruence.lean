module

import Silmaril.SSA.BasePreservation.AllocationCongruence.Inline.Thms

/-! Fresh allocation congruence and the change of equation table in
Neel Krishnaswami's base calculus. See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Ref SSA.Std SSA.BaseStructure SSA.BasePreservation
open Escape AllocationCongruence

-- No typability hypothesis on nonfresh replies and no restriction on the stoup.
example {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model ℕ) Γ l}
    {v : Tm sig .pure Γ (.base .val)} {P : Assn (model ℕ) Γ}
    {r s : RTm (model ℕ) (Addr :: Γ) l .reg}
    (d : WithHeap (.eqReg L.wk r s (((((specs ℕ).sp .alloc).postAt v .unit).star P.wk).and .fresh))) :
    Der (RuleCorrespondence.baseSpecs ℕ) (HeapTypicality.effects ℕ) (.eqReg L (.op .alloc v r) (.op .alloc v s) P) :=
  heap_fresh d

-- Literally the same judgment on the same heap. Only the table changes.
example (k : ℕ) :
    let j := wk Addr (ProducerTest.equation (JointExits.inlined ℕ k))
    ¬ Proven j ∧ WithAlloc j ∧ WithHeap j :=
  let h := (Inline.weakenings ℕ k Addr .one).1
  ⟨InlineModel.not_shifted ℕ k, h, to_heap h⟩

-- Specialization can forget arbitrarily many caller names.
example {Δ : Ctx sig} (σ : Subst ObservedBlock.Example.Params Δ) (φ : Fx) :
    WithHeap (subst (heapSubst ℕ) (InlineModel.labelEquation ℕ 4 φ) σ) ∧
    WithHeap (subst (heapSubst ℕ) (InlineModel.regionTyping ℕ 4 .tot .detNb) σ) ∧
    WithHeap (subst (heapSubst ℕ) (InlineModel.labelTyping ℕ 4 .tot .detNb) σ) :=
  ⟨to_heap (Inline.labels ℕ 4 σ φ), to_heap (Inline.region ℕ 4 σ), to_heap (Inline.label ℕ 4 σ)⟩

-- The old interpretation fails on an actual allocation expansion.
example (k : ℕ) :
    let j := Inline.instanceEq ℕ k
    j.Valid ∧ ¬ InlineModel.Interpreted j ∧ ¬ Proven j :=
  let h := Inline.separates_tables ℕ k
  ⟨AllocationCongruence.sound h.1, h.2⟩

#print axioms SSA.BasePreservation.AllocationCongruence.heap_fresh
#print axioms SSA.BasePreservation.AllocationCongruence.Inline.weakenings
#print axioms SSA.BasePreservation.AllocationCongruence.Inline.separates_tables
