module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageAlloc.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/StageAlloc.lean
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

theorem proof_curC_acell {V : RA.View 𝔸} {l : 𝔸} {c : ACell Fam} (h : c.t0 ≤ V.ts l) :
    CurC V (acell T.Fml l c).1 :=
  ⟨(over 𝔸).cur_emp V, fun l' c' e => by
    have e' : (FMap.single l c).val l' = some c' := e
    by_cases el : l' = l
    · subst el
      rw [FMap.val_single_self] at e'
      obtain rfl := Option.some.inj e'
      exact h
    · rw [FMap.val_single_of_ne el] at e'
      cases e'⟩

theorem proof_curC_hpt {V : RA.View 𝔸} {l : 𝔸} {h : Hist 𝔸} (h1 : h.lastVw ≤ V)
    (h2 : h.lastTs ≤ V.ts l) : CurC V (hpt Fam T.Fml l h).1 :=
  ⟨cur_single.2 ⟨h1, h2⟩, fun l' c e => by
    have e' : (FMap.empty : FMap 𝔸 (ACell Fam)).val l' = some c := e
    rw [FMap.val_empty] at e'
    cases e'⟩

theorem proof_eraseP_hpt (l : 𝔸) (h : Hist 𝔸) :
    (erasure 𝔸 Fam).eraseP (hpt Fam T.Fml l h) = (ptE T l h.lastVal).1 :=
  Prod.ext (Prod.ext (erase_eq_single.2 ⟨h, rfl, rfl⟩) rfl) rfl

theorem proof_eraseP_hpt_one (l : 𝔸) (t : ℕ) (ht : 0 < t) (x : Val 𝔸) (W : RA.View 𝔸) :
    (erasure 𝔸 Fam).eraseP (hpt Fam T.Fml l (Hist.one t ht (x, W))) = (ptE T l x).1 := by
  rw [proof_eraseP_hpt, Hist.lastVal_one]

theorem proof_aPart_allocAt
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (allocAtSpec T app happ) True :=
  fun {Γ l₀ Post} a v e {F F' γ d} hside hds hex hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ at hq
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  obtain rfl : q₁ = emp := hq₁
  obtain rfl : f = ((erasure 𝔸 Fam).eraseP q.1, q.2) :=
    join_func (join_comm (join_emp f)) hj
  refine aPart_node (C := Protocols.allocAtCl _ app) rfl v hds hD hVD fun l hl t _ => ?_
  obtain ⟨u, f', hu, hf', hju⟩ := hex l
    (show (((erasure 𝔸 Fam).eraseP q.1, q.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from
      ⟨_, emp, hf, rfl, join_emp _⟩)
  have hVle : V ≤ V.set l t :=
    RA.View.le_set (by rw [RA.View.ts_eq_zero fun h' => hl (hVD h')]; exact Nat.zero_le t)
  obtain ⟨pQ, p₀, hjp, e1, e2, cQ, c0, -, hp₀D⟩ :=
    Ref.Kn.split_erasure (Er := erasure 𝔸 Fam) (curC_mono hcur hVle) hqD hju.1
  refine ⟨a.at γ, fun w => (erasure 𝔸 Fam).rPrecise_semUp_of T.sem (hside w), pQ, p₀, hjp,
    ⟨by rw [e1]; exact hu.1, cQ⟩, fun p' hp' => ?_⟩
  have hD₀ : D ⊆ insert l (D ∪ supp (a.at γ)) :=
    Finset.subset_union_left.trans (Finset.subset_insert l _)
  refine hr l (fun _ => ?_) (V.set l t, (p', q.2)) ?_ _ ?_ ⟨?_, ?_, ?_⟩
  · show Disjoint (supp (𝔸 := 𝔸) (l : 𝔸)) (supp γ)
    rw [supp_name]
    exact Finset.disjoint_singleton_left.2 fun h => hl (hD h)
  · refine ⟨cellE T l (ACell.full (a.at γ) t), f', ⟨_, rfl, rfl, rfl⟩, hf', ?_, ?_⟩
    · show Join (cellE T l (ACell.full (a.at γ) t)).1 f'.1 ((erasure 𝔸 Fam).eraseP p')
      have h := (erasure 𝔸 Fam).eraseP_join hp'
      rw [e2, eraseP_acell] at h
      exact join_comm h
    · have h := hju.2
      rw [show u.2 = Obs.none from hu.2] at h
      exact h
  · refine (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ (l : 𝔸))).trans
      (Finset.union_subset (hD.trans hD₀) ?_)
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self l _)
  · exact (curC_join hp'.1).2 ⟨c0, proof_curC_acell (by rw [RA.View.set_ts_self]; exact le_refl t)⟩
  · exact (RA.View.supp_set_subset V l t).trans
      (Finset.insert_subset_insert l (hVD.trans Finset.subset_union_left))
  · rw [_root_.SSA.Specified.Ref.psupp cmem_w1 hp']
    exact Finset.union_subset (hp₀D.trans hD₀)
      ((supp_acell_subset l _).trans (Finset.insert_subset_insert l Finset.subset_union_right))

theorem proof_aPart_unshare
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v) :
    (aPart T app).OpXAt (unshareSpec T app happ) False :=
  fun {Γ l₀ Post} a v e {F F' γ d} _ hds hex hr ρ hq D hD hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ :
      CurC V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  obtain ⟨c, f, r₂, hcq, hcf, hf, hj, hq2, hjr, ht0, e2, c2, hr₂D⟩ := at_split hcur hqD hq
  have hc : c = ACell.full (a.at γ) c.t0 := ACell.ext hcq hcf rfl
  rw [hc] at hjr
  have hl : ((interp 𝔸 Fam).val v γ : 𝔸) ∈ D := hD (Ref.supp_val v γ (mem_supp_self _))
  refine aPart_node (C := unshareCl _ app) rfl v hds hD hVD
    ⟨a.at γ, _, r₂, hjr, ht0, fun Vm x pQ hpQ t ht hlt p₁ p' hp₁ hp' => ?_⟩
  -- the exchange: the frame and the part of the message read
  obtain ⟨u, f', hu, hf', hju⟩ := hex x
    (show (((erasure 𝔸 Fam).eraseP p₁, f.2) : LPart 𝔸 (StW 𝔸 Fam) T.Fml) ∈ _ from
      ⟨f, ((erasure 𝔸 Fam).eraseP pQ, Obs.none), hf, ⟨hpQ.1, rfl⟩,
        ⟨e2 ▸ (erasure 𝔸 Fam).eraseP_join hp₁, Obs.join_none_right f.2⟩⟩)
  obtain rfl : u = emp := hu
  obtain rfl : f' = ((erasure 𝔸 Fam).eraseP p₁, f.2) :=
    join_func (join_comm (join_emp f')) hju
  have hD₀ : D ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hVmD : supp (𝔸 := 𝔸) Vm ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hVD' : supp (𝔸 := 𝔸) (V ⊔ Vm) ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    (RA.View.supp_sup_subset V Vm).trans (Finset.union_subset (hVD.trans hD₀) hVmD)
  have hle : V ⊔ Vm ≤ (V ⊔ Vm).set ((interp 𝔸 Fam).val v γ) t := RA.View.le_set hlt.le
  have hcur₁ : CurC ((V ⊔ Vm).set ((interp 𝔸 Fam).val v γ) t) p₁.1 :=
    (curC_join hp₁.1).2 ⟨curC_mono c2 ((RA.View.le_sup_left V Vm).trans hle),
      curC_mono hpQ.2 ((RA.View.le_sup_right V Vm).trans hle)⟩
  refine hr x (fun h => h.elim) (_, (p', q.2)) ?_ _ ?_ ⟨?_, ?_, ?_⟩
  · refine ⟨ptE T _ x, _, rfl, hf', ?_, ?_⟩
    · show Join (ptE T ((interp 𝔸 Fam).val v γ) x).1 ((erasure 𝔸 Fam).eraseP p₁)
        ((erasure 𝔸 Fam).eraseP p')
      have h : Join ((erasure 𝔸 Fam).eraseP p₁) (ptE T ((interp 𝔸 Fam).val v γ) x).1
          ((erasure 𝔸 Fam).eraseP p') :=
        proof_eraseP_hpt_one (T := T) _ t ht x _ ▸ (erasure 𝔸 Fam).eraseP_join hp'
      exact join_comm h
    · show Join Obs.none f.2 q.2
      rw [hq2]
      exact Obs.join_none_left f.2
  · exact (Finset.subset_of_eq (supp_prod (𝔸 := 𝔸) γ x)).trans
      (Finset.union_subset (hD.trans hD₀) Finset.subset_union_right)
  · refine (curC_join hp'.1).2 ⟨hcur₁, proof_curC_hpt ?_ ?_⟩
    · rw [Hist.lastVw_one]
    · exact (Hist.lastTs_one t ht _).le.trans (RA.View.set_ts_self _ _ t).ge
  · exact (RA.View.supp_set_subset _ _ t).trans (Finset.insert_subset (hD₀ hl) hVD')
  · rw [_root_.SSA.Specified.Ref.psupp cmem_w1 hp', _root_.SSA.Specified.Ref.psupp cmem_w1 hp₁]
    refine Finset.union_subset (Finset.union_subset (hr₂D.trans hD₀)
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans
        Finset.subset_union_left))) ((supp_hpt_subset _ _).trans (Finset.insert_subset (hD₀ hl) ?_))
    rw [Hist.supp_one, supp_prod]
    exact Finset.union_subset Finset.subset_union_right
      ((RA.View.supp_set_subset _ _ t).trans (Finset.insert_subset (hD₀ hl) hVD'))

end RAV.Atomic

end SSA.Designated
