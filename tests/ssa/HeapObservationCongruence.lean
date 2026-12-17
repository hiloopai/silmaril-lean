module

import Silmaril.SSA.HeapObservationCongruence.Thms
import Silmaril.SSA.BasePreservation.InlineModel.Thms

/-! Public clients for the five standard contracts of Neel Krishnaswami's *ssa-v2*. -/

open SSA SSA.Std SSA.Ref SSA.SepAlg SSA.BaseStructure Standard SSA.HeapTypicality
open SSA.BasePreservation Escape AllocationCongruence SSA.HeapObservationCongruence

variable {Γ Δ : Ctx sig} {p : Parameters.Code ℕ Γ} {d n : ℕ}

-- Fix one partial proof with no effect promise, then quantify over caller contexts.
private theorem allCallers (path : Observed.Path p.A d n p.c)
    (h : WithHeap (.reg .part (.arr p.A (freshExit p.Q) .none) p.c p.P Fx.none)) :
    ∀ (Θ : Ctx sig) (σ : Subst Γ Θ), WithAlloc (subst (heapSubst ℕ) (ProducerTest.equation p) σ) :=
  fun _ σ => of_typing σ path h

-- The pointer escapes. An allocation alias disables the observation.
private theorem escapingPointer (σ : Subst [] Δ) :
    let p := Guarded.code ℕ
    Proven p.typing ∧ ProducerTest.Escaping p ∧ (∀ γ, ¬ IsolatedCell.Hidden p.Q γ) ∧
      emp ∉ Observed.safe p.c () ∧ WithAlloc (subst (heapSubst ℕ) (ProducerTest.equation p) σ) :=
  ⟨Guarded.typing ℕ, (Guarded.visible ℕ).1, (Guarded.visible ℕ).2, Guarded.rejects ℕ, Guarded.comparison ℕ σ⟩

-- Here only the isolated cell escapes. The very same judgment separates the tables.
open JointExits ObservedBlock.Example

private theorem inlinePath (k : ℕ) : Observed.Path .unit 3 1 (inlined ℕ k).c := by
  refine .op (n := 0) .alloc (numT k) (.observe (footprint ℕ k) ?_ (.op (n := 0) .free (.var .z) (.jump .unit)))
  rintro γ _ _ _ _ _ x y _ _ hx hy
  exact hx.1.trans hy.1.symm

private theorem isolatedCell (k : ℕ) :
    let p := inlined ℕ k
    ¬ (∀ γ, p.P.sat γ ⊆ Observed.safe p.c γ) ∧ ¬ Proven (ProducerTest.fresh p) ∧
      WithAlloc (ProducerTest.fresh p) ∧ WithHeap (ProducerTest.fresh p) := by
  have t := inline_trial ℕ k
  have no := InlineModel.not_fresh ℕ k
  have h := HeapObservationCongruence.fresh (p := inlined ℕ k) (inlinePath k) (to_heap (of_base t))
  exact ⟨fun s => no (Observed.fresh (inlinePath k) s t), no, h, to_heap h⟩

-- Even multiple fresh allocations require only separately typed expansions.
open StagedObservation.Retain

private theorem twoAllocations (k : ℕ) : WithAlloc (ProducerTest.fresh (StagedObservation.Retain.code ℕ k)) := by
  apply HeapObservationCongruence.fresh (d := 4) (n := 2) _ (to_heap (of_base (toDer (trial ℕ k))))
  refine .op (n := 1) .alloc _ (.op (n := 0) .alloc _ (.observe _ ?_ (.op (n := 0) .free _ (.jump .unit))))
  exact fun _ _ _ _ _ _ _ _ _ _ h g => h.1.trans g.1.symm

-- The original producer typing may itself use replacements of unrestricted syntax.
private theorem replaceSite (s : Site ℕ) (σ : Subst s.Γ Δ) (path : Observed.Path s.A d n s.c)
    (u : WithHeap s.produce) (a : Checked s.left) (b : Checked s.right) :
    WithHeap (subst (heapSubst ℕ) s.equation σ) :=
  (Checked.replace s path u a b).substitute σ

variable {l k : sig.LTy} {L : LTyR (model ℕ) Γ l} {M V : LTyR (model ℕ) Γ k}
  {s t : RTm (model ℕ) Γ l (.lab k)} {A : sig.Ty} {B : LTyR (model ℕ) (A :: Γ) k}

private theorem uniteEntries (a : Entry L s t M) (b : Entry L s t V) :
    WithHeap (.eqLab L s t (M.meet V)) := (HeapObservationCongruence.meet a b).equation

private theorem hideWitness (a : Entry L.wk s.wk t.wk B) :
    WithHeap (.eqLab L s t B.ex) := (HeapObservationCongruence.ex a).equation

#print axioms SSA.HeapObservationCongruence.staged
#print axioms SSA.HeapObservationCongruence.of_typing
#print axioms SSA.HeapObservationCongruence.Checked.substitute
#print axioms SSA.HeapObservationCongruence.meet
#print axioms SSA.HeapObservationCongruence.ex
#print axioms SSA.HeapObservationCongruence.Guarded.rejects
