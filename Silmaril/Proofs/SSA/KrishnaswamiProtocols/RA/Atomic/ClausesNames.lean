module

public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.Clauses.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.SafeNames.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/ClausesNames.lean
   Revision 1e57f9a6d08ccf249e943f48566cb0243248574f. See docs/ssa/ssa-v2/krishnaswami-protocols.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

namespace Atomic

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Fam Fml : Type} [Nominal 𝔸 Fam] [Nominal 𝔸 Fml]

theorem proof_smul_acell (π : FinPerm 𝔸) (l : 𝔸) (c : ACell Fam) :
    π • acell Fml l c = acell Fml (π l) (π • c) := by
  simp only [acell, Prod.smul_mk, FMap.smul_empty, FMap.smul_single]

theorem proof_smul_hpt (π : FinPerm 𝔸) (l : 𝔸) (h : Hist 𝔸) :
    π • hpt Fam Fml l h = hpt Fam Fml (π l) (π • h) := by
  simp only [hpt, Prod.smul_mk, FMap.smul_empty, FMap.smul_single]
  rfl

theorem proof_supp_acell_subset (l : 𝔸) (c : ACell Fam) :
    supp (𝔸 := 𝔸) (acell Fml l c) ⊆ insert l (supp c.fam) :=
  supp_subset fun π hπ => by
    have hc : π • c = c := smul_eq_of_fixes_supp fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_insert_of_mem (by rw [← ACell.supp_eq]; exact ha)))
    rw [proof_smul_acell, hπ l (Finset.mem_coe.2 (Finset.mem_insert_self l _)), hc]

theorem proof_supp_hpt_subset (l : 𝔸) (h : Hist 𝔸) :
    supp (𝔸 := 𝔸) (hpt Fam Fml l h) ⊆ insert l (supp h) :=
  supp_subset fun π hπ => by
    have hh : π • h = h := smul_eq_of_fixes_supp fun a ha =>
      hπ a (Finset.mem_coe.2 (Finset.mem_insert_of_mem ha))
    rw [proof_smul_hpt, hπ l (Finset.mem_coe.2 (Finset.mem_insert_self l _)), hh]

private theorem union_supp_smul {Y : Type} [Nominal 𝔸 Y] (π : FinPerm 𝔸) (A : Finset 𝔸) (y : Y) :
    A.map π.toEmbedding ∪ supp (π • y) = (A ∪ supp y).map π.toEmbedding := by
  rw [Finset.map_union, map_supp]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
private theorem join_of_smul {M : Type} [NomSepAlg 𝔸 M] {π : FinPerm 𝔸} {a b c : M}
    (h : Join (π • a) (π • b) (π • c)) : Join a b c := by
  have := NomSepAlg.join_smul π⁻¹ h
  rwa [inv_smul_smul, inv_smul_smul, inv_smul_smul] at this

private theorem kcast {B : Type} {K : XCont 𝔸 (CMem 𝔸 Fam) Fml B} {D D' : Finset 𝔸}
    {V V' : RA.View 𝔸} {b b' : B} {p p' : APart 𝔸 Fam Fml} (h : K D V b p) (eD : D = D')
    (eV : V = V') (eb : b = b') (ep : p = p') : K D' V' b' p' := by
  subst eD eV eb ep
  exact h

omit [Infinite 𝔸] in
private theorem view_eq (π : FinPerm 𝔸) (V Vm : RA.View 𝔸) (l : 𝔸) (t : ℕ) :
    π • (V ⊔ Vm ⊔ RA.View.pt l t) = π • V ⊔ π • Vm ⊔ RA.View.pt (π l) t :=
  congrArg (fun W => π • V ⊔ π • Vm ⊔ W) (RA.View.smul_pt π l t)

private theorem sl {a b z : APart 𝔸 Fam Fml} (h : Join a b z) : supp (𝔸 := 𝔸) a ⊆ supp z := by
  rw [cpart_w1 _ _ _ h]
  exact Finset.subset_union_left

private theorem sr {a b z : APart 𝔸 Fam Fml} (h : Join a b z) : supp (𝔸 := 𝔸) b ⊆ supp z := by
  rw [cpart_w1 _ _ _ h]
  exact Finset.subset_union_right

private theorem sz {a b z : APart 𝔸 Fam Fml} {E : Finset 𝔸} (h : Join a b z)
    (ha : supp (𝔸 := 𝔸) a ⊆ E) (hb : supp (𝔸 := 𝔸) b ⊆ E) : supp (𝔸 := 𝔸) z ⊆ E := by
  rw [cpart_w1 _ _ _ h]
  exact Finset.union_subset ha hb

/-- The names of the part after a write: those of the part before and of the part of the cell. -/
private theorem supp_wrote {D : Finset 𝔸} {p pQ p₁ pQ' p' : APart 𝔸 Fam Fml} (hp : supp p ⊆ D)
    (h1 : Join p pQ p₁) (h2 : Join pQ' p' p₁) : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pQ :=
  (sr h2).trans (sz h1 (hp.trans Finset.subset_union_left) Finset.subset_union_right)

/-- The names of the view after a write. -/
private theorem supp_wrote_view {E : Finset 𝔸} {V Vm : RA.View 𝔸} {l : 𝔸} (t : ℕ) (hl : l ∈ E)
    (hV : supp (𝔸 := 𝔸) V ⊆ E) (hVm : supp (𝔸 := 𝔸) Vm ⊆ E) :
    supp (𝔸 := 𝔸) (V ⊔ Vm ⊔ RA.View.pt l t) ⊆ E :=
  (RA.View.supp_sup_subset _ _).trans (Finset.union_subset
    ((RA.View.supp_sup_subset V Vm).trans (Finset.union_subset hV hVm))
    ((RA.View.supp_pt_subset l t).trans (Finset.singleton_subset_iff.2 hl)))

/-- The names of the view after `unshare`. -/
private theorem supp_set_view {E : Finset 𝔸} {V Vm : RA.View 𝔸} {l : 𝔸} (t : ℕ) (hl : l ∈ E)
    (hV : supp (𝔸 := 𝔸) V ⊆ E) (hVm : supp (𝔸 := 𝔸) Vm ⊆ E) :
    supp (𝔸 := 𝔸) ((V ⊔ Vm).set l t) ⊆ E :=
  (RA.View.supp_set_subset _ l t).trans (Finset.insert_subset_iff.2
    ⟨hl, (RA.View.supp_sup_subset V Vm).trans (Finset.union_subset hV hVm)⟩)

/-- The names of the part after `unshare`. -/
private theorem supp_unshared {E : Finset 𝔸} {V Vm : RA.View 𝔸} {l : 𝔸} {t : ℕ} {ht : 0 < t}
    {x : Val 𝔸} {p₀ pQ p₁ p' : APart 𝔸 Fam Fml} (hl : l ∈ E) (hV : supp (𝔸 := 𝔸) V ⊆ E)
    (hVm : supp (𝔸 := 𝔸) Vm ⊆ E) (hx : supp (𝔸 := 𝔸) x ⊆ E) (hp₀ : supp p₀ ⊆ E)
    (hpQ : supp pQ ⊆ E) (h1 : Join p₀ pQ p₁)
    (h2 : Join p₁ (hpt Fam Fml l (Hist.one t ht (x, (V ⊔ Vm).set l t))) p') :
    supp (𝔸 := 𝔸) p' ⊆ E := by
  refine sz h2 (sz h1 hp₀ hpQ) ((proof_supp_hpt_subset l _).trans (Finset.insert_subset_iff.2 ⟨hl, ?_⟩))
  rw [Hist.supp_one, supp_prod]
  exact Finset.union_subset hx (supp_set_view t hl hV hVm)

variable {semR : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}

private theorem sem_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    (π : FinPerm 𝔸) {Q : Fam} {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}
    (h : p ∈ semR (app Q v) V) : π • p ∈ semR (app (π • Q) (π • v)) (π • V) := by
  rw [happ]
  exact hsem π _ _ _ h

private theorem sem_of_smul
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
      π • p ∈ semR (π • φ) (π • V))
    (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)
    {π : FinPerm 𝔸} {Q : Fam} {v : Val 𝔸} {V : RA.View 𝔸} {p : APart 𝔸 Fam Fml}
    (h : π • p ∈ semR (app (π • Q) (π • v)) (π • V)) : p ∈ semR (app Q v) V := by
  have := sem_smul hsem happ π⁻¹ h
  rwa [inv_smul_smul, inv_smul_smul, inv_smul_smul, inv_smul_smul] at this

section Equiv

variable
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
    π • p ∈ semR (π • φ) (π • V))
  (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

include hsem happ

theorem proof_allocAtCl_equiv : (Protocols.allocAtCl semR app).Equiv := by
  intro π (v : Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) h l hl t ht
  have hl' : π⁻¹ l ∉ D := fun h' => hl (FinPerm.mem_map.2 h')
  obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h (π⁻¹ l) hl' t ht
  refine ⟨π • Q, fun u => ?_, π • pQ, π • p₀, NomSepAlg.join_smul π hj, ?_, fun p' hp' => ?_⟩
  · have := (hP (π⁻¹ • u)).smul hsem π
    rwa [← happ, smul_inv_smul] at this
  · have := sem_smul hsem happ π h1
    rwa [RA.View.smul_set, FinPerm.apply_inv_self] at this
  · have hj' : Join p₀ (acell Fml (π⁻¹ l) (ACell.full Q t)) (π⁻¹ • p') := by
      have := NomSepAlg.join_smul π⁻¹ hp'
      rwa [inv_smul_smul, proof_smul_acell, ACell.smul_full, inv_smul_smul] at this
    refine kcast (h2 _ hj') ?_ ?_ rfl rfl
    · rw [Finset.map_insert, Finset.map_union, FinPerm.map_map_inv, map_supp, inv_smul_smul]
      rfl
    · rw [RA.View.smul_set, inv_smul_smul]

theorem proof_casCl_equiv : (casCl semR app).Equiv := by
  rintro π (a : 𝔸 × Val 𝔸 × Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1}))
    ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨π • c, π • p₀, ?_, ?_, fun x hx hs Vm => ?_, fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  · have := NomSepAlg.join_smul π hj
    rwa [proof_smul_acell] at this
  · exact le_of_le_of_eq ht (RA.View.smul_ts_apply π V a.1).symm
  · obtain ⟨x, rfl⟩ : ∃ x₀, x = π • x₀ := ⟨π⁻¹ • x, (smul_inv_smul π x).symm⟩
    obtain ⟨Vm, rfl⟩ : ∃ V₀, Vm = π • V₀ := ⟨π⁻¹ • Vm, (smul_inv_smul π Vm).symm⟩
    have hx' : x ≠ a.2.1 := fun e => hx (congrArg (π • ·) e)
    have hs' : Sat semR (app c.fam x) := by
      obtain ⟨V₁, p₁, h₁⟩ := hs
      refine ⟨π⁻¹ • V₁, π⁻¹ • p₁, sem_of_smul hsem happ (π := π) ?_⟩
      rw [smul_inv_smul, smul_inv_smul]
      exact h₁
    refine kcast (hf x hx' hs' Vm) ?_ (eq_inv_smul_iff.2 rfl)
      ((eq_inv_smul_iff (α := Val 𝔸 ⊕ PUnit.{1})).2 rfl) (eq_inv_smul_iff.2 rfl)
    rw [union_supp_smul, union_supp_smul, FinPerm.map_map_inv]
  · obtain ⟨Vm, rfl⟩ : ∃ V₀, Vm = π • V₀ := ⟨π⁻¹ • Vm, (smul_inv_smul π Vm).symm⟩
    obtain ⟨pQ, rfl⟩ : ∃ q, pQ = π • q := ⟨π⁻¹ • pQ, (smul_inv_smul π pQ).symm⟩
    obtain ⟨p₁, rfl⟩ : ∃ q, p₁ = π • q := ⟨π⁻¹ • p₁, (smul_inv_smul π p₁).symm⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ
      (sem_of_smul hsem happ (π := π) (Q := c.fam) (v := a.2.1) hpQ) p₁ (join_of_smul hp₁)
    refine ⟨π • pQ', π • p', NomSepAlg.join_smul π h1, ?_, kcast h3 ?_
      (eq_inv_smul_iff.2 (view_eq π V Vm a.1 (t + 1)))
      ((eq_inv_smul_iff (α := Val 𝔸 ⊕ PUnit.{1})).2 rfl) (eq_inv_smul_iff.2 rfl)⟩
    · have := sem_smul hsem happ π h2
      rwa [view_eq] at this
    · rw [union_supp_smul, union_supp_smul, FinPerm.map_map_inv]

theorem proof_xchgCl_equiv : (xchgCl semR app).Equiv := by
  rintro π (a : 𝔸 × Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) ⟨c, p₀, hj, ht, hw⟩
  refine ⟨π • c, π • p₀, ?_, ?_, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  · have := NomSepAlg.join_smul π hj
    rwa [proof_smul_acell] at this
  · exact le_of_le_of_eq ht (RA.View.smul_ts_apply π V a.1).symm
  · obtain ⟨Vm, rfl⟩ : ∃ V₀, Vm = π • V₀ := ⟨π⁻¹ • Vm, (smul_inv_smul π Vm).symm⟩
    obtain ⟨x, rfl⟩ : ∃ x₀, x = π • x₀ := ⟨π⁻¹ • x, (smul_inv_smul π x).symm⟩
    obtain ⟨pQ, rfl⟩ : ∃ q, pQ = π • q := ⟨π⁻¹ • pQ, (smul_inv_smul π pQ).symm⟩
    obtain ⟨p₁, rfl⟩ : ∃ q, p₁ = π • q := ⟨π⁻¹ • p₁, (smul_inv_smul π p₁).symm⟩
    obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ
      (sem_of_smul hsem happ (π := π) (Q := c.fam) (v := x) hpQ) p₁ (join_of_smul hp₁)
    refine ⟨π • pQ', π • p', NomSepAlg.join_smul π h1, ?_, kcast h3 ?_
      (eq_inv_smul_iff.2 (view_eq π V Vm a.1 (t + 1))) ((eq_inv_smul_iff (α := Val 𝔸)).2 rfl)
      (eq_inv_smul_iff.2 rfl)⟩
    · have := sem_smul hsem happ π h2
      rwa [view_eq] at this
    · rw [union_supp_smul, union_supp_smul, union_supp_smul, FinPerm.map_map_inv]

theorem proof_unshareCl_equiv : (unshareCl semR app).Equiv := by
  rintro π (l : 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) ⟨Q, t₀, p₀, hj, ht₀, h⟩
  refine ⟨π • Q, t₀, π • p₀, ?_, ?_, fun Vm x pQ hpQ t ht hlt p₁ p' hp₁ hp' => ?_⟩
  · have := NomSepAlg.join_smul π hj
    rwa [proof_smul_acell, ACell.smul_full] at this
  · exact le_of_le_of_eq ht₀ (RA.View.smul_ts_apply π V l).symm
  · obtain ⟨Vm, rfl⟩ : ∃ V₀, Vm = π • V₀ := ⟨π⁻¹ • Vm, (smul_inv_smul π Vm).symm⟩
    obtain ⟨x, rfl⟩ : ∃ x₀, x = π • x₀ := ⟨π⁻¹ • x, (smul_inv_smul π x).symm⟩
    obtain ⟨pQ, rfl⟩ : ∃ q, pQ = π • q := ⟨π⁻¹ • pQ, (smul_inv_smul π pQ).symm⟩
    obtain ⟨p₁, rfl⟩ : ∃ q, p₁ = π • q := ⟨π⁻¹ • p₁, (smul_inv_smul π p₁).symm⟩
    obtain ⟨p', rfl⟩ : ∃ q, p' = π • q := ⟨π⁻¹ • p', (smul_inv_smul π p').symm⟩
    have hlt' : (V ⊔ Vm).ts l < t :=
      lt_of_eq_of_lt (RA.View.smul_ts_apply π (V ⊔ Vm) l).symm hlt
    have e : hpt Fam Fml (π l) (Hist.one t ht (π • x, (π • V ⊔ π • Vm).set (π l) t)) =
        π • hpt Fam Fml l (Hist.one t ht (x, (V ⊔ Vm).set l t)) := by
      rw [proof_smul_hpt, Hist.smul_one, Prod.smul_mk, RA.View.smul_set, RA.View.smul_sup]
    have hp2 : Join (π • p₁) (π • hpt Fam Fml l (Hist.one t ht (x, (V ⊔ Vm).set l t)))
        (π • p') := by
      rw [← e]
      exact hp'
    refine kcast (h Vm x pQ (sem_of_smul hsem happ (π := π) (Q := Q) (v := x) hpQ) t ht hlt' p₁ p'
      (join_of_smul hp₁) (join_of_smul hp2)) ?_
      (eq_inv_smul_iff.2 (RA.View.smul_set π (V ⊔ Vm) l t)) ((eq_inv_smul_iff (α := Val 𝔸)).2 rfl)
      (eq_inv_smul_iff.2 rfl)
    rw [union_supp_smul, union_supp_smul, union_supp_smul, FinPerm.map_map_inv]

theorem proof_atFam_equiv : XFam.Equiv (Protocols.atFam semR app) := by
  intro k C hC
  cases k with
  | inl k => simp [Protocols.atFam] at hC
  | inr o =>
    cases o with
    | allocAt =>
      cases Option.some.inj hC
      exact proof_allocAtCl_equiv hsem happ
    | cas =>
      cases Option.some.inj hC
      exact proof_casCl_equiv hsem happ
    | xchg =>
      cases Option.some.inj hC
      exact proof_xchgCl_equiv hsem happ
    | unshare =>
      cases Option.some.inj hC
      exact proof_unshareCl_equiv hsem happ

end Equiv

theorem proof_allocAtCl_names : (Protocols.allocAtCl semR app).Names := by
  intro (v : Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) _ _ hp h l hl t ht
  obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl t ht
  refine ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' => ⟨sz hp'
    ((((sr hj).trans hp).trans Finset.subset_union_left).trans (Finset.subset_insert l _)) ?_,
    h2 p' hp'⟩⟩
  exact (proof_supp_acell_subset l _).trans (Finset.insert_subset_insert l Finset.subset_union_right)

theorem proof_casCl_names : (casCl semR app).Names := by
  rintro (a : 𝔸 × Val 𝔸 × Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})) - - hp
    ⟨c, p₀, hj, ht, hf, hw⟩
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm =>
    ⟨hp.trans (Finset.subset_union_left.trans Finset.subset_union_left), hf x hx hs Vm⟩,
    fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, (supp_wrote hp hp₁ h1).trans Finset.subset_union_left, h3⟩

theorem proof_xchgCl_names : (xchgCl semR app).Names := by
  rintro (a : 𝔸 × Val 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) - - hp ⟨c, p₀, hj, ht, hw⟩
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  exact ⟨pQ', p', h1, h2, (supp_wrote hp hp₁ h1).trans
    (Finset.subset_union_left.trans Finset.subset_union_left), h3⟩

theorem proof_unshareCl_names : (unshareCl semR app).Names := by
  intro (l : 𝔸) D V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) hv hV hp hh
  obtain ⟨Q, t₀, p₀, hj, ht₀, h⟩ := hh
  have h0 : l ∈ supp (𝔸 := 𝔸) l := by
    rw [supp_name]
    exact Finset.mem_singleton_self l
  have hl : l ∈ D := hv h0
  refine ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 =>
    ⟨?_, h Vm x pQ hpQ t ht hlt p₁ p' h1 h2⟩⟩
  have hD : D ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  exact supp_unshared (hD hl) (hV.trans hD)
    (Finset.subset_union_right.trans Finset.subset_union_left)
    Finset.subset_union_right (((sl hj).trans hp).trans hD)
    (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
    h1 h2

theorem proof_atFam_names : XFam.Names (Protocols.atFam semR app) := by
  intro k C hC
  cases k with
  | inl k => simp [Protocols.atFam] at hC
  | inr o =>
    cases o with
    | allocAt =>
      cases Option.some.inj hC
      exact proof_allocAtCl_names
    | cas =>
      cases Option.some.inj hC
      exact proof_casCl_names
    | xchg =>
      cases Option.some.inj hC
      exact proof_xchgCl_names
    | unshare =>
      cases Option.some.inj hC
      exact proof_unshareCl_names

theorem proof_casCl_forget : (casCl semR app).Forget := by
  intro (a : 𝔸 × Val 𝔸 × Val 𝔸) D s V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸 ⊕ PUnit.{1})) hv hV
    hp _ hh
  obtain ⟨c, p₀, hj, ht, hf, hw⟩ := hh
  have h0 : a.1 ∈ supp (𝔸 := 𝔸) a := by
    rw [show supp (𝔸 := 𝔸) a = supp a.1 ∪ supp a.2 from supp_prod a.1 a.2, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hl : a.1 ∈ D := hv h0
  refine ⟨c, p₀, hj, ht, fun x hx hs Vm => ?_, fun Vm t pQ hpQ p₁ hp₁ => ?_⟩
  · have hD : D ⊆ D ∪ supp x ∪ supp Vm :=
      Finset.subset_union_left.trans Finset.subset_union_left
    refine ⟨hD, ?_, ?_, hp.trans hD, s, kcast (hf x hx hs Vm) ?_ rfl rfl rfl⟩
    · exact (supp_map_subset (Sum.inl : Val 𝔸 → Val 𝔸 ⊕ PUnit.{1}) (fun _ _ => rfl) x).trans
        (Finset.subset_union_right.trans Finset.subset_union_left)
    · exact (RA.View.supp_sup_subset V Vm).trans
        (Finset.union_subset (hV.trans hD) Finset.subset_union_right)
    · ext y
      simp only [Finset.mem_union]
      tauto
  · obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t pQ hpQ p₁ hp₁
    have hD : D ⊆ D ∪ supp pQ ∪ supp Vm :=
      Finset.subset_union_left.trans Finset.subset_union_left
    refine ⟨pQ', p', h1, h2, hD, ?_, ?_, ?_, s, kcast h3 ?_ rfl rfl rfl⟩
    · exact (supp_subset (x := (Sum.inr PUnit.unit : Val 𝔸 ⊕ PUnit.{1})) (t := ∅)
        fun π _ => rfl).trans (Finset.empty_subset _)
    · exact supp_wrote_view (t + 1) (hD hl) (hV.trans hD) Finset.subset_union_right
    · exact (supp_wrote hp hp₁ h1).trans Finset.subset_union_left
    · ext y
      simp only [Finset.mem_union]
      tauto

theorem proof_xchgCl_forget : (xchgCl semR app).Forget := by
  intro (a : 𝔸 × Val 𝔸) D s V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) hv hV hp _ hh
  obtain ⟨c, p₀, hj, ht, hw⟩ := hh
  have h0 : a.1 ∈ supp (𝔸 := 𝔸) a := by
    rw [show supp (𝔸 := 𝔸) a = supp a.1 ∪ supp a.2 from supp_prod a.1 a.2, supp_name]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hl : a.1 ∈ D := hv h0
  refine ⟨c, p₀, hj, ht, fun Vm t x pQ hpQ p₁ hp₁ => ?_⟩
  obtain ⟨pQ', p', h1, h2, h3⟩ := hw Vm t x pQ hpQ p₁ hp₁
  have hD : D ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  refine ⟨pQ', p', h1, h2, hD, Finset.subset_union_right, ?_, ?_, s, kcast h3 ?_ rfl rfl rfl⟩
  · exact supp_wrote_view (t + 1) (hD hl) (hV.trans hD)
      (Finset.subset_union_right.trans Finset.subset_union_left)
  · exact (supp_wrote hp hp₁ h1).trans
      (Finset.subset_union_left.trans Finset.subset_union_left)
  · ext y
    simp only [Finset.mem_union]
    tauto

theorem proof_unshareCl_forget : (unshareCl semR app).Forget := by
  intro (l : 𝔸) D s V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml (Val 𝔸)) hv hV hp _ hh
  obtain ⟨Q, t₀, p₀, hj, ht₀, h⟩ := hh
  have h0 : l ∈ supp (𝔸 := 𝔸) l := by
    rw [supp_name]
    exact Finset.mem_singleton_self l
  have hl : l ∈ D := hv h0
  refine ⟨Q, t₀, p₀, hj, ht₀, fun Vm x pQ hpQ t ht hlt p₁ p' h1 h2 => ?_⟩
  have hD : D ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hVm : supp (𝔸 := 𝔸) Vm ⊆ D ∪ supp pQ ∪ supp Vm ∪ supp x :=
    Finset.subset_union_right.trans Finset.subset_union_left
  refine ⟨hD, Finset.subset_union_right, supp_set_view t (hD hl) (hV.trans hD) hVm,
    supp_unshared (hD hl) (hV.trans hD) hVm Finset.subset_union_right (((sl hj).trans hp).trans hD)
      (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      h1 h2, s, kcast (h Vm x pQ hpQ t ht hlt p₁ p' h1 h2) ?_ rfl rfl rfl⟩
  ext y
  simp only [Finset.mem_union]
  tauto

section ForgetAlloc

variable
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (V : RA.View 𝔸) (p : APart 𝔸 Fam Fml), p ∈ semR φ V →
    π • p ∈ semR (π • φ) (π • V))
  (happ : ∀ (π : FinPerm 𝔸) (Q : Fam) (v : Val 𝔸), app (π • Q) (π • v) = π • app Q v)

include hsem happ

theorem proof_allocAtCl_forget : (Protocols.allocAtCl semR app).Forget := by
  intro (v : Val 𝔸) D s V p (K : XCont 𝔸 (CMem 𝔸 Fam) Fml 𝔸) hv hV hp hK h l hl t ht
  have hnames : ∀ (Q : Fam) (p₀ p' : APart 𝔸 Fam Fml), supp p₀ ⊆ D →
      Join p₀ (acell Fml l (ACell.full Q t)) p' →
      D ⊆ insert l (D ∪ supp Q) ∧ supp (𝔸 := 𝔸) l ⊆ insert l (D ∪ supp Q) ∧
        supp (𝔸 := 𝔸) (V.set l t) ⊆ insert l (D ∪ supp Q) ∧ supp p' ⊆ insert l (D ∪ supp Q) :=
    fun Q p₀ p' hp₀ hp' =>
      ⟨Finset.subset_union_left.trans (Finset.subset_insert l _), by
        rw [supp_name]
        exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self l _),
        (RA.View.supp_set_subset V l t).trans
          (Finset.insert_subset_insert l (hV.trans Finset.subset_union_left)),
        sz hp' ((hp₀.trans Finset.subset_union_left).trans (Finset.subset_insert l _))
          ((proof_supp_acell_subset l _).trans
            (Finset.insert_subset_insert l Finset.subset_union_right))⟩
  by_cases hls : l ∈ s
  · obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ s)
    have hbD : b ∉ D := fun h' => hb (Finset.mem_union_left _ h')
    have hπD : ∀ x ∈ D, FinPerm.swap l b x = x := fun x hx =>
      FinPerm.swap_apply_of_ne_of_ne (fun h' => hl (h' ▸ hx)) (fun h' => hbD (h' ▸ hx))
    have hπl : FinPerm.swap l b l = b := FinPerm.swap_apply_left l b
    have hπb : FinPerm.swap l b b = l := FinPerm.swap_apply_right l b
    have hinv : (FinPerm.swap l b)⁻¹ = FinPerm.swap l b := FinPerm.swap_inv l b
    have hss : ∀ {Y : Type} [Nominal 𝔸 Y] (y : Y),
        FinPerm.swap l b • FinPerm.swap l b • y = y := fun y => by
      have h3 := smul_inv_smul (FinPerm.swap l b) y
      rwa [hinv] at h3
    have hvπ : FinPerm.swap l b • v = v := smul_eq_of_fixes_supp fun y hy => hπD y (hv hy)
    have hVπ : FinPerm.swap l b • V = V := smul_eq_of_fixes_supp fun y hy => hπD y (hV hy)
    have hpπ : FinPerm.swap l b • p = p := smul_eq_of_fixes_supp fun y hy => hπD y (hp hy)
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h b hb t ht
    have hj' : Join (FinPerm.swap l b • pQ) (FinPerm.swap l b • p₀) p := by
      have := NomSepAlg.join_smul (FinPerm.swap l b) hj
      rwa [hpπ] at this
    refine ⟨FinPerm.swap l b • Q, fun u => ?_, FinPerm.swap l b • pQ, FinPerm.swap l b • p₀, hj',
      ?_, fun p' hp' => ?_⟩
    · have := (hP ((FinPerm.swap l b)⁻¹ • u)).smul hsem (FinPerm.swap l b)
      rwa [← happ, smul_inv_smul] at this
    · have := sem_smul hsem happ (FinPerm.swap l b) h1
      rwa [hvπ, RA.View.smul_set, hVπ, hπb] at this
    · obtain ⟨n1, n2, n3, n4⟩ := hnames _ _ p' ((sr hj').trans hp) hp'
      refine ⟨n1, n2, n3, n4, s.map (FinPerm.swap l b).toEmbedding, ?_⟩
      have hjb : Join p₀ (acell Fml b (ACell.full Q t)) (FinPerm.swap l b • p') := by
        have := NomSepAlg.join_smul (FinPerm.swap l b) hp'
        rwa [hss, proof_smul_acell, hπl, ACell.smul_full, hss] at this
      refine kcast (hK _ hπD _ _ _ _ (h2 _ hjb)) ?_ ?_ hπb (hss p')
      · rw [Finset.map_insert, Finset.map_union, Finset.map_union, FinPerm.map_eq_of_fixes hπD,
          map_supp, Finset.insert_union, Finset.union_right_comm]
        exact congrArg (fun z => insert z
          (D ∪ supp (FinPerm.swap l b • Q) ∪ s.map (FinPerm.swap l b).toEmbedding)) hπb
      · rw [RA.View.smul_set, hVπ, hπb]
  · have hl' : l ∉ D ∪ s := fun h' => (Finset.mem_union.1 h').elim hl hls
    obtain ⟨Q, hP, pQ, p₀, hj, h1, h2⟩ := h l hl' t ht
    refine ⟨Q, hP, pQ, p₀, hj, h1, fun p' hp' => ?_⟩
    obtain ⟨n1, n2, n3, n4⟩ := hnames Q p₀ p' ((sr hj).trans hp) hp'
    refine ⟨n1, n2, n3, n4, s, kcast (h2 p' hp') ?_ rfl rfl rfl⟩
    rw [Finset.insert_union, Finset.union_right_comm]

theorem proof_atFam_forget : XFam.Forget (Protocols.atFam semR app) := by
  intro k C hC
  cases k with
  | inl k => simp [Protocols.atFam] at hC
  | inr o =>
    cases o with
    | allocAt =>
      cases Option.some.inj hC
      exact proof_allocAtCl_forget hsem happ
    | cas =>
      cases Option.some.inj hC
      exact proof_casCl_forget
    | xchg =>
      cases Option.some.inj hC
      exact proof_xchgCl_forget
    | unshare =>
      cases Option.some.inj hC
      exact proof_unshareCl_forget

end ForgetAlloc

end Atomic

end RAV

end SSA
