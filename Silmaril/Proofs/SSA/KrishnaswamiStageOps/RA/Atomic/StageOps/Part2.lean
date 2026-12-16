module

public import Silmaril.SSA.KrishnaswamiStageOps.RA.Atomic.StageOps.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV.Atomic

open _root_.SSA.RAV.Atomic _root_.SSA.RAV

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam : Type} [Nominal 𝔸 Fam]
  {𝒩 : sig.ThrDes} {T : Ref.ThrModel (interp 𝔸 Fam) 𝒩} {app : Fam → Val 𝔸 → T.Fml}

theorem proof_aPart_xchg
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (xchgSpec T app happ) False :=
  fun {Γ l Post} a v e {F F' γ d} _ hds hex hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ at hq
  obtain ⟨q₁, f, ⟨c, hcq, hcf, rfl⟩, hf, hj⟩ := hq
  have hq2 : q.2 = f.2 := join_func hj.2 (Obs.join_none_left f.2)
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) hcur hqD hj.1
  obtain rfl : r₁ = acell T.Fml ((interp 𝔸 Fam).val v γ).1 c := eq_acell_of_eraseP e1
  have hl : ((interp 𝔸 Fam).val v γ).1 ∈ D := by
    refine hD (Ref.supp_val v γ ?_)
    have h := supp_prod (𝔸 := 𝔸) ((interp 𝔸 Fam).val v γ).1 ((interp 𝔸 Fam).val v γ).2
    exact (Finset.subset_of_eq h.symm) (Finset.mem_union_left _ (by
      rw [supp_name]
      exact Finset.mem_singleton_self _))
  refine aPart_node (C := xchgCl _ app) rfl v hds hD hVD
    ⟨c, r₂, join_comm hjr, t0_le_of_curC c1, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  -- the erasure of the part with the part of the message read
  obtain ⟨fx, h1, h2⟩ := join_assoc hj.1 ((erasure 𝔸 Fam).eraseP_join hp₁)
  obtain ⟨u, f', hu, hf', hju⟩ := hex x
    (show ((fx, f.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from
      ⟨f, ((erasure 𝔸 Fam).eraseP pQ, Obs.none), hf, ⟨hcf ▸ hpQ.1, rfl⟩,
        ⟨h1, Obs.join_none_right f.2⟩⟩)
  have hf'2 : f'.2 = f.2 := by
    have h := hju.2
    rw [show u.2 = Obs.none from hu.2] at h
    exact (join_func h (Obs.join_none_left f'.2)).symm
  obtain ⟨y, h3, h4⟩ := join_assoc hju.1 (join_comm h2)
  -- the view of the new message is current for the whole
  let Vn : RA.View 𝔸 := V ⊔ Vm ⊔ RA.View.pt ((interp 𝔸 Fam).val v γ).1 (t + 1)
  have hle : V ⊔ Vm ≤ Vn := RA.View.le_sup_left _ _
  have hcur₁ : CurC Vn p₁.1 := (curC_join hp₁.1).2
    ⟨curC_mono hcur ((RA.View.le_sup_left V Vm).trans hle),
      curC_mono hpQ.2 ((RA.View.le_sup_right V Vm).trans hle)⟩
  have hp₁D : supp (𝔸 := 𝔸) p₁ ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x := by
    rw [_root_.SSA.Specified.Ref.psupp cmem_w1 hp₁]
    exact Finset.union_subset
      (hqD.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_left)))
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨pQ', p', hjp, e1', e2', cQ', cp', -, hp'D⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) hcur₁ hp₁D h4
  refine ⟨pQ', p', hjp, ⟨by rw [e1']; exact hcf ▸ hu.1, cQ'⟩, ?_⟩
  refine hr x (fun h => h.elim) (Vn, (p', q.2)) ?_ _ ?_ ⟨cp', ?_, hp'D⟩
  · refine ⟨cellE T _ c, f', ⟨c, hcq, hcf, rfl⟩, hf', ?_, ?_⟩
    · show Join (cellE T _ c).1 f'.1 ((erasure 𝔸 Fam).eraseP p')
      rw [e2']
      exact join_comm h3
    · show Join Obs.none f'.2 q.2
      rw [hq2, hf'2]
      exact Obs.join_none_left f.2
  · exact (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ x)).trans (Finset.union_subset
      (hD.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))) Finset.subset_union_right)
  · refine (RA.View.supp_sup_subset _ _).trans (Finset.union_subset
      ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset
        (hVD.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)))
        (Finset.subset_union_right.trans Finset.subset_union_left))) ?_)
    exact (RA.View.supp_pt_subset _ (t + 1)).trans (Finset.singleton_subset_iff.2
      (Finset.subset_union_left (Finset.subset_union_left (Finset.subset_union_left hl))))

end RAV.Atomic

end SSA.Designated
