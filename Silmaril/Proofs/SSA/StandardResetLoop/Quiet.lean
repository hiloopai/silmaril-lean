module

public import Silmaril.Proofs.SSA.StandardResetLoop.Bind

/-! Propagation of effect annotations through frames, equations and loops. -/

@[expose] public noncomputable section

namespace SSA.StandardResetLoop.Proofs

open StandardReset Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

variable {X Y : Type} [Nominal ℕ X] [Nominal ℕ Y] {c d : I.T X} {P Q : Set W}
  {s t u : Finset ℕ}

theorem _root_.SSA.StandardResetLoop.Same.mono (h : Same c d P) (e : Q ⊆ P) : Same c d Q :=
  fun a p => h a (e p)

theorem _root_.SSA.StandardResetLoop.Good.mono (h : Good c P) (e : Q ⊆ P) : Good c Q :=
  fun a p => h a (e p)

theorem _root_.SSA.StandardResetLoop.Same.frame (h : Same c d P) (F) : Same c d (star P F) := by
  rintro _ ⟨a,b,hp,_,hj⟩ g w k
  obtain ⟨bg,_,j⟩ := join_assoc hj k
  exact h a hp bg w j

theorem _root_.SSA.StandardResetLoop.Good.frame (h : Good c P) (F) : Good c (star P F) := by
  rintro _ ⟨a,b,hp,_,hj⟩ g w k
  obtain ⟨bg,_,j⟩ := join_assoc hj k
  exact h a hp bg w j

theorem quiet_ret (x : X) (w : W) : Quiet (Tree.ret x) w :=
  ⟨not_ret x,fun _ _ _ _ => may_ret.trans may_ret.symm⟩

theorem _root_.SSA.StandardResetLoop.Good.ret (x : X) (P) : Good (Tree.ret x) P :=
  fun _ _ _ w _ => quiet_ret x w

theorem good_of_eq (h : Good d P) (e : Same c d P)
    (hc : Supports (↑s : Set ℕ) c) (hd : Supports (↑t : Set ℕ) d)
    (nom : I.M.Agree c d P) (nf : ∀ a ∈ P, ∀ g w, Join a g w → ¬ I.M.Faults d w) :
    Good c P := by
  intro a p g w j
  have eq := (Machine.out_eq_iff'.mp (nom a p g w j).symm).2 (nf a p g w j)
  obtain ⟨b,k⟩ := h a p g w j
  obtain ⟨l,m⟩ := e a p g w j
  exact ⟨fun t => b (l.mp t),fun i D Q f => (m i D Q f).trans ((k i D Q f).trans (raw_eq hd hc eq.1 f))⟩

theorem _root_.SSA.StandardResetLoop.Good.dagger {c : X → I.T (Y ⊕ X)} {K : Set (Y × W)}
    {J : Set (X × W)} (hc : FunSupports (↑s : Set ℕ) c)
    (hs : Supports (↑u : Set ℕ) (sumPost K J))
    (ht : ∀ x, I.M.Triple (c x) {h | (x,h) ∈ J} (sumPost K J))
    (pc : ∀ x, Good (c x) {h | (x,h) ∈ J}) (x) : Good (Tree.dagger c x) {h | (x,h) ∈ J} := by
  intro a p g w j
  constructor
  · intro h
    obtain ⟨n,m⟩ := live_elim hc h
    clear h
    induction n generalizing a w x with
    | zero => exact m
    | succ n ih =>
      obtain ⟨no,k⟩ := pc x a p g w j
      have r := stable_live (FunSupports.dagger hc)
      have q := (k false _ _ (stable_resume r (stable_pulse hc r n))).mp (m.resolve_left no)
      obtain ⟨_,y|b,v,_,e,d,⟨rfl,l⟩,_⟩ := select (raw_bit q) (hc.apply x) (supp g ∪ u)
      · exact l
      obtain ⟨a',j',p'⟩ := (ht x).exits hs p j e d
      exact ih b a' p' v j' (l.resolve_left fun t => Bool.false_ne_true t.1)
  · intro i D P f
    have s' := hc.mono (Finset.coe_subset.mpr (Finset.subset_union_left (s₁ := s) (s₂ := D)))
    have p' := f.mono (Finset.subset_union_right (s₁ := s))
    rw [may_loop s' p',may_loop s' p']
    apply exists_congr
    intro n
    induction n generalizing a w i x with
    | zero => rfl
    | succ n ih =>
      have l := stable_arms p' (stable_returns (z := true) s' p' n)
      have r := stable_arms p' (stable_returns (z := false) s' p' n)
      refine ((pc x a p g w j).2 i _ _ l).trans (retest_iff (ht x) (hc.apply x) hs p j l r ?_)
      rintro k (y|b) u v h m
      · rfl
      · exact ih b u h v m k

end SSA.StandardResetLoop.Proofs
