module

public import Silmaril.Proofs.SSA.CASChild.Steps

@[expose] public section
namespace SSA.CASChild.Proofs

open Nom RAV CASChoice CASWinners SepAlg
open scoped ProdAlg
variable {A X Y : Type} [DecidableEq A] [Infinite A] [Nominal A X] [Nominal A Y]
noncomputable section

variable {i : Thr A} {H B : Finset A} {c d e : Cfg A X}
  {K : Y → Flip.Program A X} {m n p : Mem A} {y : Y} {U : RA.View A}

omit [Infinite A] in
theorem pool_eq {σ τ : CASChild.Pool A X} (tree : ∀ j, σ.tree j = τ.tree j)
    (mode : ∀ a, σ.mode a = τ.mode a) (lock : σ.lk = τ.lk) : σ = τ := by
  refine Prod.ext (Subtype.ext (Option.some.inj (tree Thr.main))) (Prod.ext ?_ lock)
  apply FMap.ext_val
  funext a
  have t := tree (.inl a)
  have r := mode a
  change σ.thr.val a = τ.thr.val a
  rw [St.tree_inl, St.tree_inl] at t
  unfold St.mode at r
  cases x : σ.thr.val a <;> cases z : τ.thr.val a <;> rw [x, z] at t r
  · cases t
  · cases t
  · exact congrArg some (Prod.ext (Subtype.ext (Option.some.inj t)) (Option.some.inj r))

theorem le_trans (h : Le c m d n) (k : Le d n e p) : Le c m e p :=
  ⟨fun z r => k.returns z (h.returns z r), k.diverges ∘ h.diverges, k.deadlocks ∘ h.deadlocks⟩

abbrev resume (d : Cfg A X) (i : Thr A) (t : Flip.Program A X) : Cfg A X :=
  (d.1.setTree i t, d.2)

private theorem empty_at (f : Disjoint B (supp m)) : CASContinuation.MemEq B m m := by
  intro a
  cases h : m.val a with
  | none => exact .none
  | some cell =>
    refine .some ⟨fun p => Finset.disjoint_left.mp f p (FMap.dom_subset_supp m
      ((m.hdom a).mpr (h.trans_ne (Option.some_ne_none _)))), fun t => ?_⟩
    cases cell.val.msg t with
    | none => exact .none
    | some x => exact .some ⟨rfl, fun _ _ => rfl⟩

/-- When the isolated prefix reaches a singleton return, all the
temporary thread entries have gone. Only the focus view may differ. -/
theorem Group.finish (h : Group i H K (St.init (Tree.ret y), Views.init U) c d)
    (hi : i ∈ d.1.threads) (hh : H ⊆ B) (f : Disjoint B (supp (𝔸 := A) (d, n)))
    (vu : CASContinuation.ViewEq B U (d.2.view i)) :
    Le c n (resume d i (K y)) n ∧ Le (resume d i (K y)) n c n ∧
      c.1 = d.1.setTree i (K y) ∧ CASContinuation.ViewsEq B c.2 d.2 := by
  rw [supp_prod, supp_prod, Finset.disjoint_union_right, Finset.disjoint_union_right] at f
  have absent : ∀ a ∈ H, d.1.thr.val a = none := fun a ha => FMap.val_eq_none fun hit =>
    Finset.disjoint_left.mp f.1.1 (hh ha) (St.thr_dom_subset (supp_supports d.1) hit)
  have gone : ∀ a ∈ H, d.2.thr.val a = none := by
    intro a ha
    apply FMap.val_eq_none
    intro hit
    have sup : Supports (↑(supp (𝔸 := A) d.2) : Set A) d.2.thr :=
      fun π fix => congrArg Views.thr (supp_supports d.2 π fix)
    exact Finset.disjoint_left.mp f.1.2 (hh ha) (supp_subset sup (FMap.dom_subset_supp _ hit))
  have focus : c.1.tree i = some (K y) := by
    have tr := h.core.get (St.tree_init_main (Tree.finSupp_ret y))
    rw [Tree.ret_bind] at tr
    exact tr
  have eq : c.1 = d.1.setTree i (K y) := by
    apply pool_eq
    · intro j
      by_cases pos : Inside i H j
      · rcases pos with rfl | ⟨a, p, rfl⟩
        · exact focus.trans (St.tree_setTree_self hi (St.hasSupp_tree focus)).symm
        · rw [St.tree_setTree_of_ne (h.core.sep a p), St.tree_inl d.1, absent a p]
          exact h.core.tree (.inl a) p
      · rw [St.tree_setTree_of_ne (show j ≠ i from fun e => pos (.inl e)), h.peers.tree j pos]
    · intro a
      rw [St.mode_setTree]
      by_cases pos : a ∈ H
      · rw [h.core.mode a pos]; simp only [St.mode, absent a pos]; rfl
      · exact h.peers.mode a pos
    · rw [St.lk_setTree, h.peers.locks]
  have vw : CASContinuation.ViewsEq B c.2 d.2 := by
    refine ⟨fun j => ?_, fun a x _ => congrArg (fun v : RA.View A => v.ts x) (h.peers.lock a)⟩
    by_cases pos : Inside i H j
    · rcases pos with same | ⟨a, p, rfl⟩
      · subst j; rw [show c.2.view i = U from h.core.view Thr.main trivial]; exact vu
      · rw [show c.2.view (.inl a) = RA.View.zero from h.core.view (.inl a) p,
          Views.view_inl, gone a p]
        exact fun _ _ => rfl
    · rw [h.peers.view j pos]; exact fun _ _ => rfl
  have back : CASContinuation.ViewsEq B d.2 c.2 :=
    ⟨fun j x p => (vw.1 j x p).symm, fun a x p => (vw.2 a x p).symm⟩
  have mem := empty_at f.2
  have pair : c = (d.1.setTree i (K y), c.2) := Prod.ext eq rfl
  refine ⟨?_, ?_, eq, vw⟩
  · rw [pair]; exact garbage _ vw mem
  · rw [pair]; exact garbage _ back mem

end
end SSA.CASChild.Proofs
