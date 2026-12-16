module

public import Silmaril.Proofs.SSA.AtomicVisibility.Transport
public import Silmaril.Proofs.SSA.AtomicVisibility.Extension
public import Silmaril.Proofs.SSA.AtomicVisibility.Accounting.Ordinary

public section

namespace SSA.AtomicVisibility.Proofs

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A Fam Fml X : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]

variable [Nominal A X]
  {semR : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
  {Qm : RPostQ A (CMem A Fam) Fml X} {Spm : RPostS A (CMem A Fam) Fml}
  {D : Finset A} {g z : APart A Fam Fml} {σ : St A (Atomic.asig A) X}
  {vs : Views A} {m m' : Mem A} {d : WData A (Atomic.asig A) (CMem A Fam) Fml X}
  {r : Reserve A Fam Fml}

/-- The same conclusion in each case of the scheduler. -/
@[expose] def Successor (semR : RSem A (CMem A Fam) Fml) (app : Fam → Val A → Fml)
    (Qm : RPostQ A (CMem A Fam) Fml X) (Spm : RPostS A (CMem A Fam) Fml)
    (g z : APart A Fam Fml) (D : Finset A) (σ : St A (Atomic.asig A) X) (vs : Views A)
    (d : WData A (Atomic.asig A) (CMem A Fam) Fml X) (r : Reserve A Fam Fml)
    (σ' : St A (Atomic.asig A) X) (vs' : Views A) (m' : Mem A) : Prop :=
  ∃ D' d' z' r', D ⊆ D' ∧ Protocols.AGood semR app Qm Spm g D' σ' vs' m' d' z' ∧
    Reserve.Valid r' semR app d'.x z'.1 ∧ Accounting.Retained D z.1.2 z'.1.2 ∧
    Accounting.Flow D σ vs d r σ' vs' d' r' ∧ Transport σ vs d r σ' vs' d' r'

theorem to_inv {x : APart A Fam Fml} {zm : CMem A Fam} (valid : r.Valid semR app x zm) :
    AtInv semR app x zm :=
  ⟨r.locs, r.part, valid⟩

/-- Adapt Krishnaswami's `Good.step_base`. An old clause keeps the reserve
and the thread's cells, by cancellation against the unchanged frame. -/
theorem step_base (hQm : ∀ D₁ D₂, D₁ ⊆ D₂ → Qm D₁ ⊆ Qm D₂)
    (hSpm : ∀ D₁ D₂, D₁ ⊆ D₂ → Spm D₁ ⊆ Spm D₂)
    (h : Protocols.AGood semR app Qm Spm g D σ vs m d z) (valid : r.Valid semR app d.x z.1)
    {i : Thr A} {k : (Atomic.asig A).Kind} {v : (Atomic.asig A).Arg k}
    {κ' : (Atomic.asig A).Ret k → Tree (thrSig A (Atomic.asig A)).R X}
    {B : Finset A} {b : (Atomic.asig A).Ret k} {V' : RA.View A}
    (ht : σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ'))
    (hstep : (Atomic.mach A).ActStep ⟨k, (v, vs.view i)⟩ m B (b, V') m') (hB : Disjoint B D) :
    Successor semR app Qm Spm g z D σ vs d r (σ.setTree i (κ' b)) (vs.setView i V') m' := by
  obtain ⟨hi, v₁, κ, hc, hv, rfl⟩ := h.node ht
  have hv' : v₁ = v := hv
  subst hv'
  have hs := h.safe i hi
  rw [hc] at hs
  obtain ⟨G, hG, hj⟩ := h.prod.take (thr_mem_wslots.2 hi)
  have grow := Atomic.view_le _ _ _ _ _ _ _ _ hstep
  rw [← h.mem] at hstep
  cases hk : Protocols.atFam semR app k with
  | none =>
    have ez : supp (𝔸 := A) z = supp z.1 ∪ supp z.2 := supp_prod z.1 z.2
    obtain ⟨zm', hs', hm'⟩ := (besideC A Fam).step hstep
      (hB.mono_right ((Finset.subset_union_left.trans (le_of_eq ez.symm)).trans h.zD))
    obtain ⟨p', hj', hr⟩ :=
      ((hs.unfold.old (xOld_of_none hk)).base k v₁ κ rfl G.1 z.1 hj.1).2 B b V' zm' hs' hB
    have cells := (ActStep.ofC hs').1
    have valid' : r.Valid semR app d.x zm' := by
      unfold Reserve.Valid
      rw [cells]
      exact valid
    have eq : p'.2 = (d.pt i).1.2 := join_cancel (cells ▸ hj'.2) hj.1.2
    have e1 : supp (𝔸 := A) ((b, V'), zm') = supp b ∪ supp V' ∪ supp zm' := by
      rw [supp_prod, supp_prod]
    have flow : Accounting.Flow D σ vs d r (σ.setTree i (Tree.forget (κ b)))
        (vs.setView i V') (d.setThr i (κ b) (p', (d.pt i).2)) r := by
      refine .keep (Accounting.Proofs.base hi grow fun a ha u =>
        Accounting.Proofs.ordinary_mass hj hj' cells ?_ u)
      intro hn
      have e : zm'.1 = m' := hm'
      rw [e] at hn
      exact (Finset.mem_union.1 (Accounting.Proofs.ordinary hk hstep hn)).resolve_right
        (fun hb => Finset.disjoint_left.1 hB hb ha)
    refine ⟨_, _, _, r, Finset.subset_union_left.trans Finset.subset_union_left,
      h.thr_step hQm hSpm hi (c' := κ b) (p' := (p', (d.pt i).2)) (x' := d.x)
        (Finset.subset_union_left.trans Finset.subset_union_left) ?_ (to_inv valid') hm' hr
        ?_ ?_, valid', fun a _ _ => congrArg (fun x => x.val a) cells, flow, same_cells hi grow eq⟩
    · rw [show (d.setThr i (κ b) (p', (d.pt i).2)).setX d.x = d.setThr i (κ b) (p', (d.pt i).2)
        from rfl, WData.part_setThr]
      exact BigJoin.replace (thr_mem_wslots.2 hi) hG ⟨hj', hj.2⟩
    · rw [e1]
      exact Finset.subset_union_right.trans Finset.subset_union_right
    · rw [e1]
      exact (Finset.subset_union_right.trans Finset.subset_union_left).trans
        Finset.subset_union_right
  | some C =>
    obtain ⟨e, he, hxe⟩ := hG.take (Finset.mem_erase.2 ⟨by simp, ext_mem_wslots⟩)
    obtain ⟨D', p', x', Gx', zm', hD, hK, hx', hp', hm', retained, ⟨r', ch, valid'⟩, hz, hV⟩ :=
      extra hk valid hxe hj h.zD hs.supp_view (supp_act_of_supports hs.supports)
        (hs.unfold.extra k v₁ κ C rfl hk) B b V' m' hstep hB
    refine ⟨D', _, _, r', hD, h.thr_step hQm hSpm hi (c' := κ b) (p' := p') (x' := x')
      hD ?_ (to_inv valid') hm' hK hz hV, valid', retained, ?_⟩
    · rw [WData.part_setX, WData.part_setThr,
        Function.update_comm (show WSlot.thr i ≠ WSlot.ext by simp)]
      exact BigJoin.keep2 (thr_mem_wslots.2 hi) ext_mem_wslots (by simp) he hx' hp'
    · rcases ch with ⟨rfl, rfl⟩ | update
      · exact ⟨.keep (Accounting.Proofs.base (d := d) (c := κ b) (p := d.pt i) hi grow
          (fun _ _ _ => le_rfl)), same_cells hi grow rfl⟩
      · exact ⟨.act hi grow update, .act hi grow update⟩

end SSA.AtomicVisibility.Proofs
