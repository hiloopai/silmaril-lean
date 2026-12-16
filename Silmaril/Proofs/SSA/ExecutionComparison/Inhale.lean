module

public import Silmaril.SSA.ExecutionComparison.Inhale.Defs

public section

namespace SSA.ExecutionComparison.Inhale.Proofs

open Nom SepAlg Machine
open scoped Pointwise

private theorem carry (π : FinPerm ℕ) {q w o} (h : o ∈ unrestricted q w) :
    π • o ∈ unrestricted (π • q) (π • w) := by
  obtain ⟨x,p,v,h,j,rfl⟩ := h
  exact ⟨π • x, π • p, π • v, Fam.mem_smul_sat.mpr h, NomSepAlg.join_smul π j, by
    rw [Res.smul_mk, Finset.map_empty]; rfl⟩

theorem equivariant : old.Equivariant := by
  rintro π ⟨k,a⟩ w
  have he : current.Equivariant := Machine.withGhost_equivariant heap_equivariant
  cases k with
  | inl k => exact he π ⟨.inl k,a⟩ w
  | inr k =>
    cases k with
    | exhale s => exact he π ⟨.inr (.exhale s),a⟩ w
    | observe s => exact he π ⟨.inr (.observe s),a⟩ w
    | new => exact he π ⟨.inr .new,a⟩ w
    | inhale s =>
      change Fam ℕ ℕ W at a
      change some (unrestricted (π • a) (π • w)) = some ((π • ·) '' unrestricted a w)
      congr 1
      ext o
      constructor
      · intro h
        have j := carry π⁻¹ h
        rw [inv_smul_smul, inv_smul_smul] at j
        exact ⟨_,j,smul_inv_smul _ _⟩
      · rintro ⟨_,h,rfl⟩
        exact carry π h

private theorem empty_alloc : supp (𝔸 := ℕ) alloc = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

private theorem free_support :
    FunSupports (Y := Tree S.R Tick) (↑(∅ : Finset ℕ) : Set ℕ) (fun x : ℕ => (Tree.op (free x) : Tree S.R Tick)) :=
  fun π _ x => Tree.smul_op π (free x)

private theorem reveal_support : FunSupports (↑(∅ : Finset ℕ) : Set ℕ) reveal := by
  intro π _ _
  apply Tree.supports_op (s := ∅) _ π (by simp)
  intro σ _
  have eq : σ • anyName = anyName := by
    ext x : 2
    rw [Fam.smul_sat]
    change σ • ({emp} : Set W) = {emp}
    rw [Set.smul_set_singleton, NomSepAlg.smul_emp]
  exact congrArg (fun p => (⟨.inr (.inhale ()), p⟩ : S.Act)) eq

private theorem af {w v : W} {B : Finset ℕ} {l : ℕ} (h : old.Exits (Tree.op alloc) w B l v) :
    Disjoint B (supp w) ∧ old.step (free l) v = some {Res.mk ∅ (Tick.tick,w)} := by
  obtain ⟨O,e,j,b,_,d⟩ := exits_op_iff.mp h
  obtain ⟨_,a,_,rfl⟩ := alloc_mem (v := .num 0) e j b (by simp [Val.supp_eq, Val.names]) d
  refine ⟨d,?_⟩
  change (heapMachine ℕ).step ⟨.free,l⟩ _ = _
  have hm : l ∈ (w.set l (.num 0)).dom := Finset.mem_insert_self _ _
  rw [step_free, ite_eq_left hm, Heap.erase_set (fun t => a (Heap.dom_subset_supp w t))]
  rfl

private theorem run_temp {w : W} {l : ℕ} (hl : l ∉ supp w) :
    old.Exits temp w {l} Tick.tick w := by
  have a : old.Exits (Tree.op alloc) w {l} l (w.set l (.num 0)) := exits_op_iff.mpr
    ⟨_,rfl,⟨l,hl,by simp [Val.supp_eq, Val.names],rfl⟩,
      by change {l} ⊆ supp (𝔸 := ℕ) (l, w.set l (.num 0)); rw [supp_prod, supp_name]; exact Finset.subset_union_left,
      by simp [empty_alloc],Finset.disjoint_singleton_left.mpr hl⟩
  have b : old.Exits (Tree.op (free l)) (w.set l (.num 0)) ∅ Tick.tick w := exits_op_iff.mpr
    ⟨_,(af a).2,rfl,Finset.empty_subset _,Finset.disjoint_empty_left _,Finset.disjoint_empty_left _⟩
  have e := a.bind free_support (Finset.disjoint_empty_right _) b
  rw [Finset.union_empty] at e
  exact e

private theorem erase (w : W) {B : Finset ℕ} (b : Disjoint B (supp w)) :
    Res.mk B (Tick.tick,w) = Res.mk ∅ (Tick.tick,w) := by
  apply Res.mk_congr
  intro t h
  rw [supp_prod, supp_tick, Finset.empty_union] at h
  simp [Finset.disjoint_right.mp b h]

theorem temporary (w : W) : old.out temp w = old.out (Tree.ret Tick.tick) w := by
  apply Machine.OutIs.out_eq (h' := outIs_ret _ _)
  refine ⟨?_, not_diverges_op_bind equivariant (a := alloc) (d := fun l => Tree.op (free l))
    (fun _ _ => not_diverges_op) w, ?_⟩
  · intro h
    rcases Halts.of_bind equivariant equivariant.fault (Tree.supports_op (supp_supports alloc)) h ∅ with
      f | ⟨B,l,v,e,_,f⟩
    · exact (outIs_op (M := old) (a := alloc) (w := w) (step_alloc _ _)).1 f
    · exact (outIs_op (af e).2).1 f
  intro o
  constructor
  · rintro ⟨_,_,_,h,rfl⟩
    obtain ⟨B,l,v,F,x,u,e,j,_,eq⟩ := Exits.of_bind equivariant (Tree.supports_op (supp_supports alloc)) h ∅
    have t := ((outIs_op (af e).2).2.2 _).mp ⟨_,_,_,j,rfl⟩
    change Res.mk F (x,u) = Res.mk ∅ (Tick.tick,w) at t
    rw [← Res.nu_mk, t, Res.nu_mk, Finset.union_empty] at eq
    exact eq.trans (erase w (af e).1)
  · rintro rfl
    obtain ⟨l,hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) w)
    exact ⟨_,_,_,run_temp hl,(erase w (Finset.disjoint_singleton_left.mpr hl)).symm⟩

theorem observable (w : W) : old.out (temp.bind reveal) w ≠ old.out (reveal Tick.tick) w := by
  intro eq
  obtain ⟨l,hl⟩ := Infinite.exists_notMem_finset (supp (𝔸 := ℕ) w)
  have h : old.Exits (reveal Tick.tick) w ∅ l w :=
    exits_op_iff.mpr ⟨_,rfl,⟨l,emp,w,rfl,join_emp _,rfl⟩,Finset.empty_subset _,
      Finset.disjoint_empty_left _,Finset.disjoint_empty_left _⟩
  have t := (run_temp hl).bind reveal_support (Finset.disjoint_empty_right _) h
  rw [Finset.union_empty] at t
  have a := outIs_op (M := old) (a := takeName) (w := w) (O := unrestricted anyName w) rfl
  have e := ((out_eq_iff.mp eq.symm).2 a.1).1 (Res.mk {l} (l,w))
  obtain ⟨_,_,_,_,_,j⟩ := (a.2.2 _).mp (e.mpr ⟨_,_,_,t,rfl⟩)
  have d := (Res.eq_of_mk_eq_mk_empty j).2
  change Disjoint {l} (supp (𝔸 := ℕ) (l,w)) at d
  simp [supp_prod,supp_name] at d

end SSA.ExecutionComparison.Inhale.Proofs
