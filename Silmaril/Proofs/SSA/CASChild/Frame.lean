module

public import Silmaril.SSA.CASChild.Defs

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {p g m n : Mem A} {a : (Atomic.asigV A).Act} {b : (Atomic.asigV A).Ret a.kind}
    {B : Finset A}

theorem unframe (safe : (Atomic.mach A).step a p ≠ none) (j : Join p g m)
    (h : (Atomic.mach A).ActStep a m B b n) (fr : Disjoint B (supp a)) :
    ∃ q, Join q g n ∧ (Atomic.mach A).ActStep a p B b q := by
  obtain ⟨O, st, mem, sub, fresh⟩ := h
  have loc := Atomic.localAct a
  obtain ⟨q, split⟩ := loc.frame safe j st mem sub fr fresh
  obtain ⟨u, Q, ju, st', mem'⟩ :=
    loc.move safe j st mem sub fr fresh split (join_emp p)
      (by rw [NomSepAlg.supp_emp]; exact Finset.disjoint_empty_right _)
  have e := join_func ju (join_emp q)
  subst u
  rw [mem_w1 _ _ _ j, Finset.disjoint_union_right] at fresh
  refine ⟨q, split, Q, st', mem', ?_, fresh.1⟩
  rw [supp_prod, mem_w1 _ _ _ split, ← Finset.union_assoc] at sub
  rw [supp_prod]
  exact fun x hx => (Finset.mem_union.mp (sub hx)).resolve_right (Finset.disjoint_left.mp fresh.2 hx)

theorem frame (j : Join p g m) (h : (Atomic.mach A).ActStep a p B b n)
    (fr : Disjoint B (supp a)) (fg : Disjoint B (supp g)) :
    ∃ q, Join n g q ∧ (Atomic.mach A).ActStep a m B b q := by
  obtain ⟨O, st, mem, sub, fresh⟩ := h
  obtain ⟨q, Q, split, st', mem'⟩ := (Atomic.localAct a).move (by rw [st]; exact Option.some_ne_none _)
    (join_emp p) st mem sub fr fresh (join_emp n) j fg
  refine ⟨q, split, Q, st', mem', ?_, ?_⟩
  · rw [supp_prod, mem_w1 _ _ _ split, ← Finset.union_assoc, ← supp_prod]
    exact sub.trans Finset.subset_union_left
  · rw [mem_w1 _ _ _ j, Finset.disjoint_union_right]
    exact ⟨fresh, fg⟩

end
end SSA.CASChild.Proofs
