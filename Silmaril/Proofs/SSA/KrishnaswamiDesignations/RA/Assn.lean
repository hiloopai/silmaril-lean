module

public import Silmaril.SSA.KrishnaswamiDesignations.RA.Assn.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Assn.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {Mem : Type} [NomSepAlg 𝔸 Mem]
  (R : RAV.Over I.Mt Mem)

variable {R}

theorem proof_upL_sub_unique_iff {B : Set (LPart 𝔸 W T.Fml)} {V : RA.View 𝔸} {z : LPart 𝔸 Mem T.Fml}
    (hz : R.Cur V z.1.1) :
    (∀ p ∈ upL R B V, ∀ p' ∈ upL R B V, Sub p z → Sub p' z → p = p') ↔
      ∀ h ∈ B, ∀ h' ∈ B, Sub h (eraseL R z) → Sub h' (eraseL R z) → h = h' := by
  constructor
  · intro H h hh h' hh' hs hs'
    have key : ∀ x ∈ B, Sub x (eraseL R z) → ∃ p ∈ upL R B V, eraseL R p = x ∧ Sub p z := by
      rintro x hx ⟨r, hr⟩
      obtain ⟨r₁, r₂, hj, -, e₂⟩ := R.eraseP_split hr.1
      have e : eraseL R (r₂, x.2) = x := Prod.ext e₂ rfl
      exact ⟨(r₂, x.2), ⟨e.symm ▸ hx, ((R.cur_join hj.1).1 hz).2⟩, e, (r₁, r.2), ⟨hj, hr.2⟩⟩
    obtain ⟨p, hp, rfl, hsp⟩ := key h hh hs
    obtain ⟨p', hp', rfl, hsp'⟩ := key h' hh' hs'
    rw [H p hp p' hp' hsp hsp']
  · rintro H p hp p' hp' ⟨r, hr⟩ ⟨r', hr'⟩
    have e := H _ hp.1 _ hp'.1 ⟨eraseL R r, ⟨R.eraseP_join hr.1, hr.2⟩⟩
      ⟨eraseL R r', ⟨R.eraseP_join hr'.1, hr'.2⟩⟩
    exact Prod.ext (R.eraseP_inj_of_sub ⟨r.1, hr.1⟩ ⟨r'.1, hr'.1⟩ (Prod.ext_iff.1 e).1)
      (Prod.ext_iff.1 e).2

variable (R) in
theorem CAssn.proof_isPure_iff_satR {Φ : CAssn T Γ} :
    Φ.IsPure ↔ ∀ (γ : I.env Γ) (V : RA.View 𝔸) (q q' : LPart 𝔸 Mem T.Fml),
      q ∈ CAssn.satR R Φ γ V → R.Cur V q'.1.1 → q' ∈ CAssn.satR R Φ γ V := by
  constructor
  · exact fun h γ V q q' hq hc => ⟨h γ _ _ hq.1, hc⟩
  · intro h γ w w' hw
    have h1 : liftL R w ∈ CAssn.satR R Φ γ (R.vlift w.1.1 ⊔ R.vlift w'.1.1) :=
      upL_mono _ (RA.View.le_sup_left _ _) (liftL_mem_upL hw)
    have h2 := (h γ _ _ (liftL R w') h1
      (R.cur_mono (R.cur_lift w'.1.1) (RA.View.le_sup_right _ _))).1
    rwa [eraseL_liftL] at h2

section Clauses

variable {γ : I.env Γ} {V : RA.View 𝔸} {q : LPart 𝔸 Mem T.Fml}

theorem proof_upL_emp : upL R ({emp} : Set (LPart 𝔸 W T.Fml)) V = {emp} := by
  ext q
  constructor
  · rintro ⟨h, -⟩
    have h' : eraseL R q = emp := h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    exact Prod.ext (R.eq_emp_of_eraseP h1) h2
  · intro h
    have h' : q = emp := h
    subst h'
    exact ⟨Prod.ext R.eraseP_emp rfl, R.cur_emp V⟩

theorem proof_upL_star (A B : Set (LPart 𝔸 W T.Fml)) :
    upL R (SepAlg.star A B) V = SepAlg.star (upL R A V) (upL R B V) := by
  ext q
  constructor
  · rintro ⟨⟨h, f, hh, hf, hj⟩, hc⟩
    obtain ⟨p₁, p₂, hjp, e₁, e₂⟩ := R.eraseP_split hj.1
    obtain ⟨c₁, c₂⟩ := (R.cur_join hjp.1).1 hc
    exact ⟨(p₁, h.2), (p₂, f.2),
      ⟨(show eraseL R (p₁, h.2) = h from Prod.ext e₁ rfl).symm ▸ hh, c₁⟩,
      ⟨(show eraseL R (p₂, f.2) = f from Prod.ext e₂ rfl).symm ▸ hf, c₂⟩, ⟨hjp, hj.2⟩⟩
  · rintro ⟨q₁, q₂, ⟨h₁, c₁⟩, ⟨h₂, c₂⟩, hj⟩
    exact ⟨⟨eraseL R q₁, eraseL R q₂, h₁, h₂, ⟨R.eraseP_join hj.1, hj.2⟩⟩,
      (R.cur_join hj.1.1).2 ⟨c₁, c₂⟩⟩

theorem proof_mem_satR_liftA (P : Assn I.toInterpretation Γ) :
    q ∈ CAssn.satR R (liftA T P) γ V ↔
      R.erase q.1.1 ∈ P.sat γ ∧ q.1.2 = emp ∧ q.2 = Obs.none ∧ R.Cur V q.1.1 :=
  ⟨fun h => ⟨h.1.1, h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩⟩

theorem proof_mem_satR_handle (v : Tm S .pure Γ (.base T.tid)) (Q : FmlIn T Γ) :
    q ∈ CAssn.satR R (handle v Q) γ V ↔
      q.1 = hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ) ∧ q.2 = Obs.none := by
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨R.eq_hdl_of_eraseP h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, ?_⟩
    · show R.eraseP q.1 = _
      rw [h1, R.eraseP_hdl]
    · rw [h1]
      exact R.cur_emp V

theorem proof_mem_satR_cellA (fr : ℚ) (hfr : 0 < fr) (hfr' : fr ≤ 1) (s : Bool)
    (v : Tm S .pure Γ (.base T.lck)) (Rf : FmlIn T Γ) :
    q ∈ CAssn.satR R (cellA fr hfr hfr' s v Rf) γ V ↔
      q.1 = cell Mem (T.lckN.nm (I.val v γ)) ⟨fr, s, Rf.at γ, hfr, hfr'⟩ ∧ q.2 = Obs.none ∧
        Precise T.sem (Rf.at γ) := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, -⟩
    have h1' : R.eraseP q.1 = cell W (T.lckN.nm (I.val v γ)) ⟨fr, s, Rf.at γ, hfr, hfr'⟩ := h1
    exact ⟨R.eq_cell_of_eraseP h1', h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨?_, h2, h3⟩, ?_⟩
    · show R.eraseP q.1 = cell W (T.lckN.nm (I.val v γ)) ⟨fr, s, Rf.at γ, hfr, hfr'⟩
      rw [h1, R.eraseP_cell]
    · rw [h1]
      exact R.cur_emp V

theorem proof_satR_obsA (m : WithTop ℕ) (O : Finset ℕ) :
    CAssn.satR R (obsA T Γ m O) γ V = obsL 𝔸 Mem T.Fml m O := by
  ext q
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨R.eq_emp_of_eraseP h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, ?_⟩
    · show R.eraseP q.1 = emp
      rw [h1, R.eraseP_emp]
    · rw [h1]
      exact R.cur_emp V

theorem proof_mem_satR_obsAny :
    q ∈ CAssn.satR R (obsAny T Γ) γ V ↔ q.1 = emp ∧ q.2 ≠ Obs.none := by
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩
    exact ⟨R.eq_emp_of_eraseP h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨?_, h2⟩, ?_⟩
    · show R.eraseP q.1 = emp
      rw [h1, R.eraseP_emp]
    · rw [h1]
      exact R.cur_emp V

end Clauses

end Ref

namespace RAV

open _root_.SSA.RAV

open Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

theorem proof_mem_satR_pt {Γ : Ctx Std.sigD16} (l : Tm Std.sigD16 .pure Γ (.base .loc))
    (v : Tm Std.sigD16 .pure Γ (.base .val)) {γ : (SC.Std.model 𝔸).env Γ} {V : RA.View 𝔸}
    {q : LPart 𝔸 (Mem 𝔸) (SC.Std.thr 𝔸).Fml} :
    q ∈ CAssn.satR (overT 𝔸) (liftA (SC.Std.thr 𝔸) (SC.Std.pt l v)) γ V ↔
      ∃ h : Hist 𝔸, q.1.1 = FMap.single ((SC.Std.model 𝔸).val l γ) ⟨h⟩ ∧
        h.lastVal = (SC.Std.model 𝔸).val v γ ∧ h.lastVw ≤ V ∧
        h.lastTs ≤ V.ts ((SC.Std.model 𝔸).val l γ) ∧ q.1.2 = emp ∧ q.2 = Obs.none := by
  rw [proof_mem_satR_liftA]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h1' : erase q.1.1 = Heap.single ((SC.Std.model 𝔸).val l γ) ((SC.Std.model 𝔸).val v γ) := h1
    obtain ⟨h, e, hv⟩ := erase_eq_single.1 h1'
    have hc : Cur V (FMap.single ((SC.Std.model 𝔸).val l γ) ⟨h⟩ : Mem 𝔸) := e ▸ h4
    exact ⟨h, e, hv, (cur_single.1 hc).1, (cur_single.1 hc).2, h2, h3⟩
  · rintro ⟨h, e, hv, c1, c2, h2, h3⟩
    refine ⟨?_, h2, h3, ?_⟩
    · show erase q.1.1 = Heap.single ((SC.Std.model 𝔸).val l γ) ((SC.Std.model 𝔸).val v γ)
      exact erase_eq_single.2 ⟨h, e, hv⟩
    · show Cur V q.1.1
      rw [e]
      exact cur_single.2 ⟨c1, c2⟩

end RAV

end SSA.Designated
