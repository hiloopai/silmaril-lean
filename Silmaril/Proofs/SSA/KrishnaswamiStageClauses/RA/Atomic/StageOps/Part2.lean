module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageOps.Part1.Thms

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

theorem proof_aPart_cas
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (casSpec T app happ) False :=
  fun {Γ l Post} a v e {F F' γ d} _ hds hex hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  obtain ⟨c, f, r₂, hcq, hcf, hf, hj, hq2, hjr, ht0, -⟩ := at_split hcur hqD hq
  refine aPart_node (C := casCl _ app) rfl v hds hD hVD
    ⟨c, r₂, hjr, ht0, fun x hx hs Vm => ?_, fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  · -- a failure: no exchange
    obtain ⟨u, f', hu, hf', hju⟩ := hex (Sum.inl x)
      (show (f : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from ⟨f, emp, hf, rfl, join_emp f⟩)
    obtain rfl : u = emp := hu
    obtain rfl : f' = f := join_func (join_comm (join_emp f')) hju
    have hD₀ : D ⊆ D ∪ supp x ∪ supp Vm :=
      Finset.subset_union_left.trans Finset.subset_union_left
    obtain ⟨Vs, ps, hps⟩ := hs
    refine hr (Sum.inl x) (fun h => h.elim) (V ⊔ Vm, q) ?_ _ ?_
      ⟨curC_mono hcur (RA.View.le_sup_left V Vm), ?_, hqD.trans hD₀⟩
    · exact ⟨cellE T _ c, f', ⟨⟨c, hcq, hcf, rfl⟩,
        Or.inr ⟨x, rfl, hx, (erasure 𝔸 Fam).eraseP ps, hcf ▸ hps.1⟩⟩, hf', hj,
        hq2 ▸ Obs.join_none_left f'.2⟩
    · refine (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ _)).trans
        (Finset.union_subset (hD.trans hD₀) ?_)
      exact (supp_subset fun π hπ => congrArg Sum.inl (smul_eq_of_fixes_supp hπ)).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact (RA.View.supp_sup_subset V Vm).trans
        (Finset.union_subset (hVD.trans hD₀) Finset.subset_union_right)
  · -- the success
    obtain ⟨fx, h1, h2⟩ := join_assoc hj ((erasure 𝔸 Fam).eraseP_join hp₁)
    obtain ⟨u, f', hu, hf', hju⟩ := hex (Sum.inr PUnit.unit)
      (show ((fx, f.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from
        ⟨f, ((erasure 𝔸 Fam).eraseP pQ, Obs.none), hf, ⟨hcf ▸ hpQ.1, rfl⟩,
          ⟨h1, Obs.join_none_right f.2⟩⟩)
    have hD₀ : D ⊆ D ∪ supp pQ ∪ supp Vm :=
      Finset.subset_union_left.trans Finset.subset_union_left
    have hle : V ⊔ Vm ≤ V ⊔ Vm ⊔ RA.View.pt ((interp 𝔸 Fam).val v γ).1 (t + 1) :=
      RA.View.le_sup_left _ _
    obtain ⟨pQ', p', hjp, e1', cQ', cp', hp'D, hj'⟩ :=
      exch_split hcur hpQ.2 ((RA.View.le_sup_left V Vm).trans hle)
        ((RA.View.le_sup_right V Vm).trans hle) hp₁ (hqD.trans hD₀)
        (Finset.subset_union_right.trans Finset.subset_union_left) h2 hju.1
    refine ⟨pQ', p', hjp, ⟨by rw [e1']; exact hcf ▸ hu.1, cQ'⟩, ?_⟩
    refine hr (Sum.inr PUnit.unit) (fun h => h.elim) (_, (p', q.2)) ?_ _ ?_ ⟨cp', ?_, hp'D⟩
    · refine ⟨cellE T _ c, f', ⟨⟨c, hcq, hcf, rfl⟩, Or.inl rfl⟩, hf', hj', ?_⟩
      have h := hju.2
      rw [show u.2 = Obs.none from hu.2] at h
      show Join Obs.none f'.2 q.2
      rw [hq2]
      exact h
    · refine (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ _)).trans
        (Finset.union_subset (hD.trans hD₀) ?_)
      exact (supp_subset fun π _ => rfl).trans (Finset.empty_subset _)
    · exact supp_newView (hVD.trans hD₀) Finset.subset_union_right (hD₀ (hD (loc_mem v γ)))

end RAV.Atomic

end SSA.Designated
