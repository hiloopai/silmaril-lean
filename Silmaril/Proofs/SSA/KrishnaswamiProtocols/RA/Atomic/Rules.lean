module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Rules.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Triple.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Rules.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]
  {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml} {s : Finset 𝔸}

theorem Protocols.ATriple.proof_allocAt (hmono : semR.Mono) {Q : Fam} {w : Val 𝔸}
    (hprec : ∀ u, RPrecise semR (app Q u)) (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (semR (app Q w))
      (opA Fml (.inr .allocAt) w)
      fun l => atTok Fml 1 l Q := by
  intro D V p hs hV hp
  refine Protocols.aSafe_allocAt_iff.2 ⟨supports_opA (hw.trans hs), hV, fun l hl t _ => ?_⟩
  have hVl : V ≤ V.set l t := RA.View.le_set (by
    rw [RA.View.ts_eq_zero fun h' => hl (hV h')]
    exact Nat.zero_le t)
  refine ⟨Q, hprec, p, emp, join_emp p, hmono _ _ _ hVl hp, fun p' hp' => ?_⟩
  obtain rfl := join_func (join_comm hp') (join_emp _)
  refine rSafeX_ret_iff.2 ⟨supports_ret_of ?_, ?_, ?_⟩
  · show supp (𝔸 := 𝔸) (l : 𝔸) ⊆ _
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self l _)
  · exact (RA.View.supp_set_subset V l t).trans
      (Finset.insert_subset_insert l (hV.trans Finset.subset_union_left))
  · exact ⟨ACell.full Q t, rfl, rfl, by rw [ACell.full_t0, RA.View.set_ts_self], rfl⟩

theorem Protocols.ATriple.proof_cas (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w w' : Val 𝔸}
    {P R : VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : R.Mono) {φ : Val 𝔸 → Prop}
    (hex : ∀ V, vstar P (semR (app Q w)) V ⊆ vstar (semR (app Q w')) R V)
    (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s) (hw : supp (𝔸 := 𝔸) w ⊆ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .cas) (l, w, w'))
      fun b => vstar (atTok Fml q l Q) fun V =>
        {p | (∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x ∧ p ∈ P V) ∨ (b = Sum.inr PUnit.unit ∧ p ∈ R V)} := by
  rintro D V p hs hV ⟨_, pP, hj, ⟨c, rfl, rfl, ht, rfl⟩, hpP⟩
  have harg : supp (𝔸 := 𝔸) ((l, w, w') : 𝔸 × Val 𝔸 × Val 𝔸) ⊆ D := by
    rw [supp_prod, supp_prod, supp_name]
    exact Finset.union_subset (Finset.singleton_subset_iff.2 (hs hl))
      (Finset.union_subset (hw.trans hs) (hw'.trans hs))
  refine Protocols.aSafe_cas_iff.2 ⟨supports_opA harg, hV, c, pP, join_comm hj, ht, ?_, ?_⟩
  · intro x hx hsat Vm
    refine rSafeX_ret_iff.2 ⟨Machine.supports_ret_inl.2 (supports_ret_of
      (Finset.subset_union_right.trans Finset.subset_union_left)), ?_, ?_⟩
    · exact (RA.View.supp_sup_subset V Vm).trans (Finset.union_subset
        (hV.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        Finset.subset_union_right)
    · exact ⟨_, pP, hj, ⟨c, rfl, rfl, ht.trans (RA.View.le_sup_left V Vm l), rfl⟩,
        Or.inl ⟨x, rfl, hx, hφ x hsat, hP _ _ (RA.View.le_sup_left V Vm) hpP⟩⟩
  · intro Vm t pQ hpQ p₁ hp₁
    obtain ⟨x, h1, h2⟩ := join_assoc hj hp₁
    have hle : V ⊔ Vm ≤ V ⊔ Vm ⊔ RA.View.pt l (t + 1) := RA.View.le_sup_left _ _
    obtain ⟨pQ', r, h3, hpQ', hr⟩ := hex (V ⊔ Vm) ⟨pP, pQ, h1,
      hP _ _ (RA.View.le_sup_left V Vm) hpP, hmono _ _ _ (RA.View.le_sup_right V Vm) hpQ⟩
    obtain ⟨p', h4, h5⟩ := join_assoc h3 (join_comm h2)
    refine ⟨pQ', p', h5, hmono _ _ _ hle hpQ', rSafeX_ret_iff.2
      ⟨Machine.supports_ret_inr.2 fun π _ => Tree.smul_ret π _, ?_, ?_⟩⟩
    · refine (RA.View.supp_sup_subset _ _).trans (Finset.union_subset
        ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset
          (hV.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          Finset.subset_union_right)) ?_)
      exact (RA.View.supp_pt_subset l (t + 1)).trans (Finset.singleton_subset_iff.2
        (Finset.subset_union_left (Finset.subset_union_left (hs hl))))
    · exact ⟨_, r, join_comm h4, ⟨c, rfl, rfl, ht.trans ((RA.View.le_sup_left V Vm).trans hle l),
        rfl⟩, Or.inr ⟨rfl, hR _ _ hle hr⟩⟩

theorem Protocols.ATriple.proof_xchg (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w' : Val 𝔸}
    {P : VAssn 𝔸 Fam Fml} {R : Val 𝔸 → VAssn 𝔸 Fam Fml} (hP : P.Mono) (hR : ∀ x, (R x).Mono)
    (hex : ∀ x V, vstar P (semR (app Q x)) V ⊆ vstar (semR (app Q w')) (R x) V) (hl : l ∈ s)
    (hw' : supp (𝔸 := 𝔸) w' ⊆ s) :
    Protocols.ATriple semR app s (vstar (atTok Fml q l Q) P)
      (opA Fml (.inr .xchg) (l, w'))
      fun x => vstar (atTok Fml q l Q) (R x) := by
  rintro D V p hs hV ⟨_, pP, hj, ⟨c, rfl, rfl, ht, rfl⟩, hpP⟩
  have harg : supp (𝔸 := 𝔸) ((l, w') : 𝔸 × Val 𝔸) ⊆ D := by
    rw [supp_prod, supp_name]
    exact Finset.union_subset (Finset.singleton_subset_iff.2 (hs hl)) (hw'.trans hs)
  refine Protocols.aSafe_xchg_iff.2 ⟨supports_opA harg, hV, c, pP, join_comm hj, ht, ?_⟩
  intro Vm t x pQ hpQ p₁ hp₁
  obtain ⟨y, h1, h2⟩ := join_assoc hj hp₁
  have hle : V ⊔ Vm ≤ V ⊔ Vm ⊔ RA.View.pt l (t + 1) := RA.View.le_sup_left _ _
  obtain ⟨pQ', r, h3, hpQ', hr⟩ := hex x (V ⊔ Vm) ⟨pP, pQ, h1,
    hP _ _ (RA.View.le_sup_left V Vm) hpP, hmono _ _ _ (RA.View.le_sup_right V Vm) hpQ⟩
  obtain ⟨p', h4, h5⟩ := join_assoc h3 (join_comm h2)
  refine ⟨pQ', p', h5, hmono _ _ _ hle hpQ', rSafeX_ret_iff.2
    ⟨supports_ret_of Finset.subset_union_right, ?_, ?_⟩⟩
  · refine (RA.View.supp_sup_subset _ _).trans (Finset.union_subset
      ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset
        (hV.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)))
        (Finset.subset_union_right.trans Finset.subset_union_left))) ?_)
    exact (RA.View.supp_pt_subset l (t + 1)).trans (Finset.singleton_subset_iff.2
      (Finset.subset_union_left (Finset.subset_union_left (Finset.subset_union_left (hs hl)))))
  · exact ⟨_, r, join_comm h4, ⟨c, rfl, rfl, ht.trans ((RA.View.le_sup_left V Vm).trans hle l),
      rfl⟩, hR x _ _ hle hr⟩

theorem Protocols.ATriple.proof_unshare (hmono : semR.Mono) {l : 𝔸} {Q : Fam} (hl : l ∈ s) :
    Protocols.ATriple semR app s (atTok Fml 1 l Q)
      (opA Fml (.inr .unshare) l)
      fun x => vstar (ptsTo Fam Fml l x) (semR (app Q x)) := by
  rintro D V p hs hV ⟨c, hq, rfl, ht, rfl⟩
  have hc : ACell.full c.fam c.t0 = c := ACell.ext hq.symm rfl rfl
  have harg : supp (𝔸 := 𝔸) l ⊆ D := by
    rw [supp_name]
    exact Finset.singleton_subset_iff.2 (hs hl)
  refine Protocols.aSafe_unshare_iff.2 ⟨supports_opA harg, hV, c.fam, c.t0, emp, ?_, ht, ?_⟩
  · rw [hc]
    exact join_comm (join_emp _)
  intro Vm x pQ hpQ t ht' hlt p₁ p' h1 h2
  obtain rfl := join_func (join_comm h1) (join_emp _)
  have hle : V ⊔ Vm ≤ (V ⊔ Vm).set l t := RA.View.le_set (Nat.le_of_lt hlt)
  refine rSafeX_ret_iff.2 ⟨supports_ret_of Finset.subset_union_right, ?_, ?_⟩
  · refine (RA.View.supp_set_subset _ l t).trans (Finset.insert_subset
      (Finset.subset_union_left (Finset.subset_union_left (Finset.subset_union_left (hs hl))))
      ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset
        (hV.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)))
        (Finset.subset_union_right.trans Finset.subset_union_left))))
  · exact ⟨_, _, join_comm h2, ⟨_, Hist.lastVal_one t ht' x _, by rw [Hist.lastVw_one],
      by rw [Hist.lastTs_one, RA.View.set_ts_self], rfl⟩,
      hmono _ _ _ ((RA.View.le_sup_right V Vm).trans hle) hpQ⟩

theorem Protocols.ATriple.proof_readAt (hmono : semR.Mono) {q : ℚ} {l : 𝔸} {Q : Fam} {w : Val 𝔸}
    {φ : Val 𝔸 → Prop} (hφ : ∀ x, Sat semR (app Q x) → φ x) (hl : l ∈ s)
    (hw : supp (𝔸 := 𝔸) w ⊆ s) :
    Protocols.ATriple semR app s (atTok Fml q l Q)
      (opA Fml (.inr .cas) (l, w, w))
      fun b => vstar (atTok Fml q l Q)
        (vpure 𝔸 Fam Fml (b = Sum.inr PUnit.unit ∨ ∃ x, b = Sum.inl x ∧ x ≠ w ∧ φ x)) := by
  have h := Protocols.ATriple.proof_cas (app := app) (s := s) (q := q) (l := l) (w := w) (w' := w) hmono
    (vpure_mono (𝔸 := 𝔸) (Fam := Fam) (Fml := Fml) True)
    (vpure_mono (𝔸 := 𝔸) (Fam := Fam) (Fml := Fml) True) (Q := Q)
    (fun V p ⟨a, b, hj, ⟨_, ha⟩, hb⟩ => ⟨b, a, join_comm hj, hb, trivial, ha⟩) hφ hl hw hw
  refine h.conseq subset_rfl (fun V p hp => vstar_emp hp) ?_
  rintro b V p ⟨a, r, hj, ha, hr⟩
  rcases hr with ⟨x, rfl, hx, hφx, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact ⟨a, emp, hj, ha, Or.inr ⟨x, rfl, hx, hφx⟩, rfl⟩
  · exact ⟨a, emp, hj, ha, Or.inl rfl, rfl⟩

end Atomic

end RAV

end SSA
