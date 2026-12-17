module

public import Silmaril.SSA.BasePreservation.ObservedHeaps.Defs
import Silmaril.Proofs.SSA.BasePreservation.ObservedHeaps.Barrier
import Silmaril.Proofs.SSA.BasePreservation.ObservedHeaps.Replies

/-! # An alias allowed by safety and excluded by the return promise

Independent example for **Neel Krishnaswami**'s *ssa-v2*.
See `docs/ssa/ssa-v2/comparisons/base-observed-heaps.md`. -/

public section
namespace SSA.BasePreservation.ObservedHeaps
open Ref SSA.Std SepAlg BaseStructure Standard Escape HeapTypicality

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig}

/-- Only a raw allocation alias offers a numeric word. -/
theorem offer_iff (γ : (model N).env Γ) (a k b : N) (w : Heap N) :
    w ∈ (offer N Γ).sat (((γ, a), k), b) ↔
      b = k ∧ ((∃ z, w = Heap.single b (.name z)) ∨ k = a ∧ w = Heap.single b (.num 0)) :=
  Proofs.offer_iff γ a k b w

theorem path : Observed.Path Coarse.Data 5 2 (program N Γ) := Proofs.path

/-- Safety holds even when the allocation reply equals the generated pointer. -/
theorem safe_empty (γ : (model N).env Γ) : emp ∈ Observed.safe (program N Γ) γ :=
  Proofs.safe_empty γ

variable {E : EffAlg (model N)} {L : LTyR (model N) Δ (.arr Coarse.Data)}
  {P : Assn (model N) Δ} {δ : (model N).env Δ} {m : Mode} {ε : E.E Δ} {R : Rule → Prop}

/-- Any typing must allow every pointer, even one named by the caller. -/
theorem pointer (σ : Subst Γ Δ) (d : Der (specs N) E (.reg m L ((program N Γ).subst σ) P ε))
    (hp : emp ∈ P.sat δ) (b : N) : emp ∈ L.at δ (Val.name b) :=
  Proofs.pointer σ d hp b

/-- Without fresh-action typing, the exit must also allow zero. -/
theorem number (σ : Subst Γ Δ) (no : ¬ R .opFresh)
    (d : On (specs N) E R (.reg m L ((program N Γ).subst σ) P ε))
    (hp : emp ∈ P.sat δ) : emp ∈ L.at δ (Val.num 0) :=
  Proofs.number σ no d hp

/-- Even partial retyping of the original code at the stronger exit is impossible. -/
theorem no_direct {φ : Fx} (x : N) {U : Assn (model N) [Addr]} (h : emp ∈ U.sat ((), x)) :
    ¬ Proven (.reg m (.arr Coarse.Data (freshExit ((Weakening.result N).substS (Subst.ofRen Ren.wk).lift.lift)) .one)
      (program N []).wk U φ) :=
  Proofs.no_direct x h

variable (N)

/-- No disjoint edit of this producer confines all its observation footprints. -/
theorem remaining : IsolatedCell.Remaining (code N) := Proofs.remaining

/-- The private name occurs in the reply. Both owned heaps are empty. -/
theorem escaping : ProducerTest.Escaping (code N) := Proofs.escaping

/-- The earlier pass stopping at allocation does not qualify. -/
theorem stopped : ¬ ObservationRelay.Ready (code N) (ObservationRelay.relay false (code N).c) :=
  Proofs.stopped

theorem trial : Proven (ProtectedNames.trial (code N)) := Proofs.trial

/-- Every proof of the trial uses fresh allocation. -/
theorem needs_fresh : ¬ On (specs N) (effects N) (fun r => r ≠ .opFresh) (ProtectedNames.trial (code N)) :=
  Proofs.needs_fresh

/-- The original producer and specification compare at the extra caller address. -/
theorem comparison : Proven (ProducerTest.fresh (code N)) :=
  Observed.fresh (p := code N) path (by rintro γ _ rfl; exact safe_empty γ) (trial N)

end SSA.BasePreservation.ObservedHeaps
