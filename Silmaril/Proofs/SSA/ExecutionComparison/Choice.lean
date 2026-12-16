module

public import Silmaril.SSA.ExecutionComparison.Choice.Defs

public section

namespace SSA.ExecutionComparison.Choice.Proofs

open Nom SepAlg Machine
open scoped Pointwise

private theorem he : M.Equivariant := Machine.withGhost_equivariant heap_equivariant
private theorem hi : M.NoInvent := Machine.withGhost_noInvent heap_noInvent Heap.w1

private theorem fixed (s : SortCode) (π : FinPerm ℕ) (x : el s) : π • x = x := by
  cases s with
  | bit => cases x <;> rfl
  | count => rfl

private theorem supp_pair (s : SortCode) (x : el s) :
    supp (𝔸 := ℕ) (x, (emp : W)) = ∅ :=
  Finset.subset_empty.mp (supp_subset (fun π _ => Prod.ext (fixed s π x) (NomSepAlg.smul_emp π)))

private theorem sa (s : SortCode) (D : Finset ℕ) : Supports (↑D : Set ℕ) (Tree.op (a s) : Tree S.R (el s)) := by
  apply Tree.supports_op
  intro π _
  have h : π • emptyFam s = emptyFam s := by
    ext x : 2
    rw [Fam.smul_sat]
    change π • ({emp} : Set W) = {emp}
    rw [Set.smul_set_singleton, NomSepAlg.smul_emp]
  exact congrArg (fun p => (⟨.inr (.inhale s), p⟩ : S.Act)) h

private def allResults (X : Type) [Nominal ℕ X] (w : W) : Set (Res ℕ (X × W)) :=
  {o | ∃ x, o = Res.mk ∅ (x,w)}

private theorem step (s : SortCode) (w : W) :
    M.step (a s) w = some (allResults (el s) w) := by
  change some (inhaleSet (emptyFam s) w) = _
  congr 1
  ext o
  constructor
  · rintro ⟨x, p, u, rfl, j, _, rfl⟩
    exact ⟨x, by rw [supp_pair, Finset.empty_sdiff, join_func j (join_emp _)]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x, emp, w, rfl, join_emp _, by simp [supp_pair], by rw [supp_pair, Finset.empty_sdiff]⟩

private theorem exits (s : SortCode) (w v : W) (B : Finset ℕ) (x : el s) :
    M.Exits (Tree.op (a s)) w B x v ↔ B = ∅ ∧ v = w := by
  refine (exits_op_iff (M := M) (a := a s) (x := x)).trans ?_
  rw [step]
  constructor
  · rintro ⟨O,he,h,hs,_⟩
    cases Option.some.inj he
    obtain ⟨y,j⟩ := h
    obtain ⟨h,d⟩ := Res.eq_of_mk_eq_mk_empty j
    exact ⟨disjoint_self.mp (d.mono_right hs), congrArg Prod.snd h⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨_,rfl,⟨x,rfl⟩, Finset.empty_subset _, Finset.disjoint_empty_left _, Finset.disjoint_empty_left _⟩

private theorem collect {Y : Type} [Nominal ℕ Y] (s : SortCode) (d : el s → Tree S.R Y)
    (hd : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) d) (w : W) (O : el s → Set (Res ℕ (Y × W)))
    (h : ∀ x, M.OutIs (d x) w (O x)) :
    M.OutIs ((Tree.op (a s)).bind d) w {o | ∃ x, o ∈ O x} := by
  have k := OutIs.bind he hi (sa s ∅) hd (outIs_op (step s w)) ∅ (Finset.Subset.refl _)
    (O' := fun _ x _ => O x) (fun B x v e _ => ((exits s w v B x).mp e).2.symm ▸ h x)
  apply k.congr
  ext o
  constructor
  · rintro ⟨B,x,v,t,e,_,j,rfl⟩
    rw [((exits s w v B x).mp e).1, Res.nu_empty]
    exact ⟨x,j⟩
  · rintro ⟨x,j⟩
    exact ⟨∅,x,w,o,(exits s w w ∅ x).mpr ⟨rfl,rfl⟩,Finset.disjoint_empty_left _,j,(Res.nu_empty _).symm⟩

private theorem ds (D : Finset ℕ) : FunSupports (↑D : Set ℕ) down := by
  rintro π _ ⟨_ | n⟩ <;> exact Tree.smul_ret π _

private theorem ms (D : Finset ℕ) : FunSupports (↑D : Set ℕ) choose :=
  fun π h _ => sa .count D π h

private theorem cs (D : Finset ℕ) : FunSupports (↑D : Set ℕ) coin :=
  fun π h _ => sa .bit D π h

theorem square (w : W) : M.out ((coin ()).bind (hat choose)) w = M.out ((choose ()).bind down) w := by
  have right := collect .count down (ds ∅) w _ (fun n => outIs_ret (pred n) w)
  have sh : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) (hat (Y := Unit) choose) := by
    rintro π hp (x|x)
    · exact Tree.smul_ret π _
    change π • ((choose x).bind _) = _
    rw [Tree.smul_bind, ms ∅ π hp]
    congr 1
    funext n
    exact Tree.smul_ret π _
  let O : Bit → Set (Res ℕ ((Unit ⊕ Count) × W)) :=
    Sum.elim (fun y => {Res.mk ∅ (Sum.inl y, w)}) (fun _ => {o | ∃ n : Count, o = Res.mk ∅ (Sum.inr n, w)})
  have left := collect .bit (hat choose) sh w O (by
    rintro (x|x)
    · exact outIs_ret _ _
    · exact collect .count (fun n => Tree.ret (Sum.inr n)) (fun π _ _ => Tree.smul_ret π _) w _
        (fun n => outIs_ret (Sum.inr n) w))
  apply left.out_eq
  apply right.congr
  ext o
  constructor
  · rintro ⟨⟨_|n⟩,h⟩
    · exact ⟨.inl (), h⟩
    · exact ⟨.inr (), ⟨n⟩, h⟩
  · rintro ⟨(_|_),h⟩
    · exact ⟨⟨0⟩,h⟩
    · obtain ⟨n,j⟩ := h
      exact ⟨⟨n.val+1⟩,j⟩

private theorem ep (X : Type) [Nominal ℕ X] (D : Finset ℕ) : Supports (↑D : Set ℕ) (emptyPart X) := by
  intro π _
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change π⁻¹ • p.2 = emp ↔ p.2 = emp
  rw [inv_smul_eq_iff, NomSepAlg.smul_emp]

private theorem empty_sum (X Y : Type) : sumPost (emptyPart X) (emptyPart Y) = emptyPart (X ⊕ Y) := by
  ext ⟨(_|_),_⟩ <;> rfl

private theorem total (s : SortCode) (x : el s) :
    M.TripleTotal (Tree.op (a s)) {emp} (emptyPart (el s)) := by
  constructor
  · rintro u rfl g w j
    refine ⟨(outIs_op (step s w)).1, ?_⟩
    intro B y v e
    obtain ⟨rfl,rfl⟩ := (exits s w v B y).mp e
    exact ⟨∅,y,emp,_,rfl,Finset.disjoint_empty_left _,⟨∅,ep _ ∅,Finset.disjoint_empty_left _⟩,j,rfl⟩
  · intro _ _ _ w _
    refine ⟨not_diverges_op, fun h => ?_⟩
    have j := Option.some.inj ((step s w).symm.trans (blocked_op_iff.mp h))
    have hx : Res.mk ∅ (x,w) ∈ allResults (el s) w := ⟨x,rfl⟩
    rw [j] at hx
    exact hx

theorem simulation (g : W) (D : Finset ℕ) (hg : supp g ⊆ D) :
    M.SimHyp coin down choose (emptyPart Unit) (emptyPart Unit) (emptyPart Count) g D := by
  refine ⟨he,hi,cs D,ds D,ms D,hg,?_,?_,ep _ D,ep _ D,?_,?_,?_,?_⟩
  · rw [empty_sum]; exact ep _ D
  · rw [empty_sum]; exact ep _ D
  · rw [empty_sum]; exact fun _ => (total .bit (.inl ())).1
  · rw [empty_sum]; exact fun _ => Triple.ret (ep _ D) (fun _ h => h)
  · exact fun _ => total .count ⟨0⟩
  · exact fun _ _ _ _ w _ => square w

theorem countdown (n : Count) : Tree.dagger down n = Tree.ret () := by
  obtain ⟨n⟩ := n
  induction n with
  | zero => rw [Tree.dagger_fix, down, pred, Tree.ret_bind]; rfl
  | succ n ih => rw [Tree.dagger_fix, down, pred, Tree.ret_bind]; exact ih

theorem unbounded (w : W) : M.Diverges (Tree.dagger coin ()) w := by
  apply LoopDiverges.diverges he (cs ∅) (D := ∅) (Finset.Subset.refl _)
  exact ⟨fun _ _ => True,trivial,fun _ v _ =>
    .inr ⟨∅,(),v,(exits .bit v v ∅ (.inr ())).mpr ⟨rfl,rfl⟩,Finset.disjoint_empty_left _,trivial⟩⟩

theorem lost_divergence (w : W) :
    M.out (Tree.dagger coin ()) w ≠ M.out ((choose ()).bind (Tree.dagger down)) w := by
  intro eq
  have h := collect .count (Tree.dagger down) (ds ∅).dagger w
    (fun _ => {Res.mk ∅ ((),w)}) (fun n => by rw [countdown]; exact outIs_ret _ _)
  exact h.2.1 (((out_eq_iff.mp eq.symm).2 h.1).2.mpr (unbounded w))

end SSA.ExecutionComparison.Choice.Proofs
