module

public import Silmaril.Proofs.SSA.ThreadLaws.Nontermination.Separate
public import Silmaril.SSA.Krishnaswami.Conc.CtxSound.Thms

/-! Equality of the closed scheduler outcomes for all eight typed terms.
Use Neel Krishnaswami's adequacy theorem (P5) for the still environment. -/

public section

namespace Silmaril.Proofs.SSA.ThreadLaws.Nontermination

open _root_.SSA Nom Ref SepAlg Std
open Silmaril.SSA.ThreadLaws.Commute Silmaril.SSA.ThreadLaws.Nontermination
open scoped ProdAlg

noncomputable section

local instance : SepAlg Share := (inferInstance : NomSepAlg ℤ Share).toSepAlg

private theorem bottom_div {D : Finset ℤ} {p : Share} :
    Pool.DivG M T.sem emp D (Pool.Cfg.closed 0 ⊥ p : Cfg) :=
  ⟨fun _ σ => σ.AtBot, ⟨0, _, FMap.val_single_self _ _⟩, fun _ _ h => .inl h⟩

private theorem div {c : T.Tr Unit} (hc : c = ⊥ ∨ c = freed) :
    Pool.DivAt M T.sem (Pool.Env.still Unit emp) known (Pool.Cfg.closed 0 c full) () () := by
  rw [Pool.divAt_still_iff]
  rcases hc with rfl | rfl
  · exact bottom_div
  · obtain ⟨N, hs⟩ := free_step
    exact Pool.DivG.step (.mk (Pool.fitsAt_closed (join_emp full)) hs
      (Finset.disjoint_empty_left _)) bottom_div

private theorem stays {D B D' : Finset ℤ} {p : Share} {σ : Cfg}
    (hr : Pool.RunG M T.sem emp D (Pool.Cfg.closed 0 ⊥ p) B D' σ) : 0 ∈ σ.pool.dom := by
  cases hr with
  | refl => simp [Pool.Cfg.closed]
  | step hs _ => cases hs with
    | mk _ hs _ => exact (no_bot_step hs).elim

private theorem no_end {c : T.Tr Unit} (hc : c = ⊥ ∨ c = freed) (σ : Cfg) :
    ¬ Pool.Ends M T.sem (Pool.Env.still Unit emp) known (Pool.Cfg.closed 0 c full) () σ () := by
  rw [Pool.ends_still_iff]
  rintro ⟨he, _, _, hr⟩
  have nonempty : 0 ∈ σ.pool.dom := by
    rcases hc with rfl | rfl
    · exact stays hr
    · cases hr with
      | refl => simp [Pool.Cfg.closed]
      | step hs hr => cases hs with
        | mk _ hs _ =>
          have ht : (Pool.Cfg.closed 0 freed full).pool.val 0 = some (freed, full) :=
            FMap.val_single_self _ _
          have only : ∀ t ∈ (Pool.Cfg.closed 0 freed full).pool.dom, t = 0 := by
            simp [Pool.Cfg.closed]
          obtain rfl := only _ hs.mem_pool
          obtain ⟨_, _, _, _, h, _, _, _, _, _, eq⟩ := hs.base_inv ht
          have hσ : (Pool.Cfg.closed 0 freed full).setThr 0 ⊥ (h, full.2) =
              Pool.Cfg.closed 0 ⊥ (h, full.2) := by
            simp [Pool.Cfg.closed, Pool.Cfg.setThr, Pool.fmap_single_insert]
          rw [eq, hσ] at hr
          exact stays hr
  simp [he] at nonempty

private theorem serial_out {r : CTm T Γ (.arr .unit) .reg} (hv : CValidReg L r owns.assn)
    (hr : r.den arg = ⊥ ∨ r.den arg = freed) : closedOut r = some {none} := by
  let c : T.Tr Unit := r.den arg
  have hs : Pool.SafeRet M T.sem known c full :=
    safeD_univ (hv arg _ input known arg_known full_known)
  have hf : Pool.FitsAt T.sem (Pool.Cfg.closed 0 c full) emp full :=
    Pool.fitsAt_closed (join_emp full)
  have ht : (0 : ℤ) ∈ known := Finset.mem_insert_self _ _
  have hw : supp (𝔸 := ℤ) full.1 ⊆ known := by
    have hk := full_known
    rw [supp_prod] at hk
    exact Finset.subset_union_left.trans hk
  have hE : M.Equivariant := Model.mt_equivariant equivariant
  have hI : M.NoInvent := Model.mt_noInvent noInvent Heap.w1
  have htok : full.2.2.2.dom ⊆ known := Finset.empty_subset _
  have hd : M.withSched.Diverges (run (St.init (Tree.forget c))) full.1 :=
    (Pool.diverges_closed_iff_divAt hE hs hf htok ht).2 (div hr)
  have hx : ∀ o, ¬ M.withSched.ExitsTo (run (St.init (Tree.forget c))) full.1 o := by
    intro o hex
    obtain ⟨σ, _, _, _, _, he, _⟩ := (Pool.exitsTo_closed_iff_ends hE hI hs hf htok ht hw).1 hex
    exact no_end hr σ he
  have hn := Pool.safeD_not_faults hE Heap.w1 hs hw (join_emp full.1)
  change M.withSched.out (run (St.init (Tree.forget c))) full.1 = _
  rw [Pool.out_eq_some hn]
  simp [hd, hx]

private theorem same_out {s t : CTm T Γ (.arr .unit) .reg}
    (he : CEqReg (poolEq ℤ) L s t owns.assn) : closedOut s = closedOut t := by
  obtain ⟨hs, ht, hp⟩ := (ceqReg_pool_iff equivariant noInvent Heap.w1 localAct).1 he
  exact (hp.out_eq equivariant noInvent Heap.w1 hs ht arg input (join_emp full.1)).1

theorem closed {r : CTm T Γ (.arr .unit) .reg}
    (h : r ∈ forms empty spin free ∨ r ∈ forms owns free spin) : closedOut r = some {none} := by
  have hv := valid h
  have hf := serial_out finish_spin.right (.inr free_right)
  have hb := serial_out finish_free.right (.inl spin_right)
  simp only [forms, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl)
  · exact serial_out hv (.inl spin_left)
  · exact (same_out (past_spin.trans finish_spin)).trans hf
  · exact (same_out finish_spin).trans hf
  · exact hf
  · exact serial_out hv (.inr free_left)
  · exact (same_out first_free).trans (serial_out first_free.right (.inr free_left))
  · exact (same_out finish_free).trans hb
  · exact hb

end

end Silmaril.Proofs.SSA.ThreadLaws.Nontermination
