module

public import Silmaril.SSA.RunEffects.DetLoop.Heap.Defs
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Heap

/-! The nonreturning heap witness in Neel Krishnaswami's typed SC machine. -/

public section

namespace SSA.RunEffects.DetLoop

open Nom SepAlg Pool Designated.SC.Std
open scoped ProdAlg Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {w : Heap A}

/-- Even a precise exhale faults. The typed machine filters out this ghost action. -/
theorem exhale_faults (s : SSA.Std.sigD16.Ty) (P : (model A).sig.Arg (.inr (.exhale s))) (h : Heap A) :
    (model A).Mt.step ⟨.inr (.exhale s), P⟩ h = none :=
  Machine.only_step_not (fun x => x) h

theorem clearHeap_support (h : w.dom ⊆ D) : Supports (↑D : Set A) (clearHeap (X := X) w) :=
  Proofs.freeThenBot_support (by rwa [Finset.toList_toFinset])

/-- The only outcome in every compatible frame is divergence. -/
theorem clearHeap_det (w : Heap A) : (model A).Mt.Det (clearHeap (X := X) w) {w} :=
  Proofs.clearHeap_det w

theorem clearHeap_diverges (w : Heap A) : (model A).Mt.Diverges (clearHeap (X := X) w) w :=
  Proofs.clearHeap_diverges w

variable {F : Type} [Nominal A F] {sem : F → Set (Part A (Heap A) F)}
  {E : Pool.Env A (Heap A) F X} [MulAction (FinPerm A) E.Q]
  {q : E.Q} {T : Tbl A (Heap A) F} {t : A} {o : Option F} {k : Tok A F}

/-- Run the frees with the observer stationary. Its part, all tokens, the
table, the thread identity and the reservation are unchanged. -/
theorem clearHeap_reach
    (known : Known E D (Cfg.one T t (clearHeap w).thrF (w, k) o) q)
    (fit : Fits sem (Cfg.one T t (clearHeap (X := X) w).thrF (w, k) o) (E.part q)) :
    (sys (model A).Mt sem E).Reach
      (D, Cfg.one T t (clearHeap w).thrF (w, k) o, q)
      (D, Cfg.one T t ⊥ (emp, k) o, q) :=
  Proofs.clearHeap_reach known fit

end SSA.RunEffects.DetLoop
