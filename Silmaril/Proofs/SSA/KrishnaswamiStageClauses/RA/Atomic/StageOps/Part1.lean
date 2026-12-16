module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageOps.lean
   Revision ba3d87698082dbf9c06f1f019977db8371870361. See docs/ssa/ssa-v2/krishnaswami-stage-clauses.md. -/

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

theorem proof_at_split {V : RA.View 𝔸} {D : Finset 𝔸} {q : LPart 𝔸 (CMem 𝔸 Fam) T.Fml} {qa : ℚ}
    {l : 𝔸} {Q : Fam} {A : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)}
    (hcur : CurC V q.1.1) (hqD : supp (𝔸 := 𝔸) q.1 ⊆ D)
    (hq : ∃ q₁ f, q₁ ∈ atE T qa l Q ∧ f ∈ A ∧
      Join q₁ f (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml)) :
    ∃ (c : ACell Fam) (f : LPart 𝔸 (StW 𝔸 Fam) T.Fml) (r₂ : APart 𝔸 Fam T.Fml),
      c.q = qa ∧ c.fam = Q ∧ f ∈ A ∧ Join (cellE T l c).1 f.1 ((erasure 𝔸 Fam).eraseP q.1) ∧
        q.2 = f.2 ∧ Join r₂ (acell T.Fml l c) q.1 ∧ c.t0 ≤ V.ts l ∧
        (erasure 𝔸 Fam).eraseP r₂ = f.1 ∧ CurC V r₂.1 ∧ supp (𝔸 := 𝔸) r₂ ⊆ D := by
  obtain ⟨q₁, f, ⟨c, hcq, hcf, rfl⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, -, hr₂D⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) hcur hqD hj.1
  obtain rfl : r₁ = acell T.Fml l c := eq_acell_of_eraseP e1
  exact ⟨c, f, r₂, hcq, hcf, hf, hj.1, join_func hj.2 (Obs.join_none_left f.2), join_comm hjr,
    t0_le_of_curC c1, e2, c2, hr₂D⟩

theorem proof_exch_split {V Vm Vn : RA.View 𝔸} {D' : Finset 𝔸} {q pQ p₁ : APart 𝔸 Fam T.Fml}
    {x fx u f' : Part 𝔸 (StW 𝔸 Fam) T.Fml}
    (hcur : CurC V q.1) (hpQ : CurC Vm pQ.1) (hV : V ≤ Vn) (hVm : Vm ≤ Vn)
    (hp₁ : Join q pQ p₁) (hqD : supp (𝔸 := 𝔸) q ⊆ D') (hpQD : supp (𝔸 := 𝔸) pQ ⊆ D')
    (h2 : Join x fx ((erasure 𝔸 Fam).eraseP p₁)) (hju : Join u f' fx) :
    ∃ pQ' p' : APart 𝔸 Fam T.Fml, Join pQ' p' p₁ ∧ (erasure 𝔸 Fam).eraseP pQ' = u ∧
      CurC Vn pQ'.1 ∧ CurC Vn p'.1 ∧ supp (𝔸 := 𝔸) p' ⊆ D' ∧
      Join x f' ((erasure 𝔸 Fam).eraseP p') := by
  obtain ⟨y, h3, h4⟩ := join_assoc hju (join_comm h2)
  have hcur₁ : CurC Vn p₁.1 := (curC_join hp₁.1).2 ⟨curC_mono hcur hV, curC_mono hpQ hVm⟩
  have hp₁D : supp (𝔸 := 𝔸) p₁ ⊆ D' := by
    rw [_root_.SSA.Specified.Ref.psupp cmem_w1 hp₁]
    exact Finset.union_subset hqD hpQD
  obtain ⟨pQ', p', hjp, e1', e2', cQ', cp', -, hp'D⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) hcur₁ hp₁D h4
  refine ⟨pQ', p', hjp, e1', cQ', cp', hp'D, ?_⟩
  rw [e2']
  exact join_comm h3

theorem proof_supp_newView {V Vm : RA.View 𝔸} {l : 𝔸} {t : ℕ} {D' : Finset 𝔸}
    (hV : supp (𝔸 := 𝔸) V ⊆ D') (hVm : supp (𝔸 := 𝔸) Vm ⊆ D') (hl : l ∈ D') :
    supp (𝔸 := 𝔸) (V ⊔ Vm ⊔ RA.View.pt l t) ⊆ D' :=
  (RA.View.supp_sup_subset _ _).trans (Finset.union_subset
    ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset hV hVm))
    ((RA.View.supp_pt_subset l t).trans (Finset.singleton_subset_iff.2 hl)))

theorem proof_loc_mem {Γ : Ctx sig} {B : sig.Ty} (v : Tm sig .pure Γ (.prod (.base .loc) B))
    (γ : (interp 𝔸 Fam).env Γ) : ((interp 𝔸 Fam).val v γ).1 ∈ supp (𝔸 := 𝔸) γ := by
  refine Ref.supp_val v γ ?_
  have h := supp_prod (𝔸 := 𝔸) ((interp 𝔸 Fam).val v γ).1 ((interp 𝔸 Fam).val v γ).2
  exact (Finset.subset_of_eq h.symm) (Finset.mem_union_left _ (by
    rw [supp_name]
    exact Finset.mem_singleton_self _))

theorem proof_aPart_xchg_via_split
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (xchgSpec T app happ) False :=
  fun {Γ l Post} a v e {F F' γ d} _ hds hex hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  obtain ⟨c, f, r₂, hcq, hcf, hf, hj, hq2, hjr, ht0, -⟩ := proof_at_split hcur hqD hq
  refine aPart_node (C := xchgCl _ app) rfl v hds hD hVD
    ⟨c, r₂, hjr, ht0, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  -- the erasure of the part with the part of the message read
  obtain ⟨fx, h1, h2⟩ := join_assoc hj ((erasure 𝔸 Fam).eraseP_join hp₁)
  obtain ⟨u, f', hu, hf', hju⟩ := hex x
    (show ((fx, f.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from
      ⟨f, ((erasure 𝔸 Fam).eraseP pQ, Obs.none), hf, ⟨hcf ▸ hpQ.1, rfl⟩,
        ⟨h1, Obs.join_none_right f.2⟩⟩)
  have hD₀ : D ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hle : V ⊔ Vm ≤ V ⊔ Vm ⊔ RA.View.pt ((interp 𝔸 Fam).val v γ).1 (t + 1) :=
    RA.View.le_sup_left _ _
  obtain ⟨pQ', p', hjp, e1', cQ', cp', hp'D, hj'⟩ :=
    proof_exch_split hcur hpQ.2 ((RA.View.le_sup_left V Vm).trans hle)
      ((RA.View.le_sup_right V Vm).trans hle) hp₁ (hqD.trans hD₀)
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      h2 hju.1
  refine ⟨pQ', p', hjp, ⟨by rw [e1']; exact hcf ▸ hu.1, cQ'⟩, ?_⟩
  refine hr x (fun h => h.elim) (_, (p', q.2)) ?_ _ ?_ ⟨cp', ?_, hp'D⟩
  · refine ⟨cellE T _ c, f', ⟨c, hcq, hcf, rfl⟩, hf', hj', ?_⟩
    have h := hju.2
    rw [show u.2 = Obs.none from hu.2] at h
    show Join Obs.none f'.2 q.2
    rw [hq2]
    exact h
  · exact (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ x)).trans
      (Finset.union_subset (hD.trans hD₀) Finset.subset_union_right)
  · exact proof_supp_newView (hVD.trans hD₀)
      (Finset.subset_union_right.trans Finset.subset_union_left) (hD₀ (hD (proof_loc_mem v γ)))

theorem proof_casEx_smul {S S' : Set (LPart 𝔸 (StW 𝔸 Fam) T.Fml)} (π : FinPerm 𝔸)
    (hS : ∀ p ∈ S, π • p ∈ S') {x : Val 𝔸 ⊕ PUnit} {p : LPart 𝔸 (StW 𝔸 Fam) T.Fml}
    (hp : p ∈ casEx S x) : π • p ∈ casEx S' (π • x) := by
  cases x with
  | inl y =>
    obtain rfl : p = emp := hp
    exact NomSepAlg.smul_emp π
  | inr u => exact hS p hp

end RAV.Atomic

end SSA.Designated
