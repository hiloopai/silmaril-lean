module

public import Silmaril.SSA.KrishnaswamiCAS.RA.SafetyRel.Thms
public import Silmaril.SSA.Krishnaswami9BA.Conc.Thread.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SafetyThread.lean
   Revision bed92cca65c5cd18f093585f182c6932944f0ddc. See docs/ssa/ssa-v2/krishnaswami-cas.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

section Nodes

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)]
  [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {MR : Machine 𝔸 (S.withView 𝔸) Mem} {Fml : Type} [Nominal 𝔸 Fml] {semR : RSem 𝔸 Mem Fml}
  {X : Type} [Nominal 𝔸 X] {Q : RPostQ 𝔸 Mem Fml X} {Sp : RPostS 𝔸 Mem Fml} {D : Finset 𝔸}
  {V : RA.View 𝔸} {p : Part 𝔸 Mem Fml}

/-- A clause of `RSafeDF` for another kind of node holds of a node. -/
local macro "other_node" : tactic =>
  `(tactic| (intros; first
      | (have h := Tree.node_kind_eq ‹Tree.node _ _ = Tree.node _ _›; cases h; done)
      | exact (Tree.ret_ne_node _ _ _ (Eq.symm ‹Tree.node _ _ = Tree.ret _›)).elim))

theorem proof_rSafeD_stop
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hm : (V, p) ∈ Sp D) :
    RSafeD MR semR Q Sp D V
      (Tree.node (⟨.inr .stop, PUnit.unit⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · exact fun _ _ => hm

theorem proof_rSafeD_fork {P Qf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .fork, (P, Qf)⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR P) {pc pp : Part 𝔸 Mem Fml}
    (hpc : pc ∈ semR P V) (hj : Join pc pp p)
    (h : ∀ a ∉ D,
      RSafeD MR semR (fun _ => ∅) (stopPost semR Qf) (insert a D) V (κ (Sum.inr PUnit.unit)) pc ∧
      ∀ pp', Join pp (hdl Mem a Qf) pp' →
        RSafeD MR semR Q Sp (insert a D) V (κ (Sum.inl a)) pp') :
    RSafeD MR semR Q Sp D V
      (Tree.node (⟨.inr .fork, (P, Qf)⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro P' Qf' κ' e
    obtain ⟨hv, rfl⟩ := Tree.node_mk_inj e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show ((P, Qf) : Fml × Fml) = (P', Qf') from hv)
    exact ⟨hP, pc, pp, hpc, hj, h⟩

theorem proof_rSafeD_join {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (h : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, ∀ p', Join p₀ pq p' →
      RSafeD MR semR Q Sp (D ∪ supp pq ∪ supp Va) (V ⊔ Va) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .join, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, h⟩

theorem proof_rSafeD_detach {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .detach, a⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Qf : Fml} {p₀ : Part 𝔸 Mem Fml} (hj : Join p₀ (hdl Mem a Qf) p)
    (he : ∀ (Va : RA.View 𝔸), ∀ pq ∈ semR Qf Va, pq = emp)
    (h : RSafeD MR semR Q Sp D V (κ PUnit.unit) p₀) :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .detach, a⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro a' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Qf, p₀, hj, he, h⟩

theorem proof_rSafeD_newlock {Rf : Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .newlock, Rf⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) (hP : RPrecise semR Rf) {pR p₀ : Part 𝔸 Mem Fml}
    (hm : pR ∈ semR Rf V) (hj : Join pR p₀ p)
    (h : ∀ ℓ ∉ D, ∀ p', Join p₀ (cell Mem ℓ (LCell.full false Rf)) p' →
      RSafeD MR semR Q Sp (insert ℓ D) V (κ ℓ) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .newlock, Rf⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro Rf' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨hP, pR, p₀, hm, hj, h⟩

theorem proof_rSafeD_acquire {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ : Part 𝔸 Mem Fml} (hh : cl.held = false)
    (hj : Join p₀ (cell Mem ℓ cl) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR cl.fml Vl, ∀ p₁ p',
      Join p₀ (cell Mem ℓ (cl.setHeld true)) p₁ → Join p₁ pR p' →
        RSafeD MR semR Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .acquire, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, hh, hj, h⟩

theorem proof_rSafeD_release {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .release, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {cl : LCell Fml} {p₀ pR p₁ : Part 𝔸 Mem Fml}
    (hh : cl.held = true) (hP : RPrecise semR cl.fml) (hj : Join p₀ (cell Mem ℓ cl) p)
    (hm : pR ∈ semR cl.fml V) (hj' : Join pR p₁ p₀)
    (h : ∀ p', Join p₁ (cell Mem ℓ (cl.setHeld false)) p' →
      RSafeD MR semR Q Sp D V (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨cl, p₀, pR, p₁, hh, hP, hj, hm, hj', h⟩

theorem proof_rSafeD_destroy {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .destroy, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (hs : Supports (↑D : Set 𝔸) (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ))
    (hV : supp (𝔸 := 𝔸) V ⊆ D) {Rf : Fml} {p₀ : Part 𝔸 Mem Fml}
    (hj : Join p₀ (cell Mem ℓ (LCell.full false Rf)) p)
    (h : ∀ (Vl : RA.View 𝔸), ∀ pR ∈ semR Rf Vl, ∀ p', Join p₀ pR p' →
      RSafeD MR semR Q Sp (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) (κ PUnit.unit) p') :
    RSafeD MR semR Q Sp D V (Tree.node (⟨.inr .destroy, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) κ) p := by
  refine RSafeD.fold ?_
  constructor <;> try other_node
  · exact hs
  · exact hV
  · intro ℓ' κ' e
    obtain ⟨rfl, rfl⟩ := Tree.node_mk_inj e
    exact ⟨Rf, p₀, hj, h⟩

end Nodes

end RAV

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Mem : Type} [NomSepAlg 𝔸 Mem] {R : RAV.Over I.Mt Mem} {T : ThrModelD16 I}

section Rules

theorem proof_rpsupp (R : RAV.Over I.Mt Mem) {a b c : Part 𝔸 Mem T.Fml} (h : Join a b c) :
    supp (𝔸 := 𝔸) c = supp a ∪ supp b :=
  part_W1 R.w1 _ _ _ h

theorem proof_supp_rcell_setHeld (ℓ : 𝔸) (cl : LCell T.Fml) (b : Bool) :
    supp (𝔸 := 𝔸) (cell Mem ℓ (cl.setHeld b)) = supp (cell Mem ℓ cl) := by
  rw [supp_cell, supp_cell]
  rfl

theorem Kn.proof_split {V : RA.View 𝔸} {D : Finset 𝔸} {r : Part 𝔸 Mem T.Fml} {h₁ h₂ : Part 𝔸 W T.Fml}
    (hc : R.Cur V r.1) (hr : supp (𝔸 := 𝔸) r ⊆ D) (hj : Join h₁ h₂ (R.eraseP r)) :
    ∃ r₁ r₂ : Part 𝔸 Mem T.Fml, Join r₁ r₂ r ∧ R.eraseP r₁ = h₁ ∧ R.eraseP r₂ = h₂ ∧
      R.Cur V r₁.1 ∧ R.Cur V r₂.1 ∧ supp (𝔸 := 𝔸) r₁ ⊆ D ∧ supp (𝔸 := 𝔸) r₂ ⊆ D := by
  obtain ⟨r₁, r₂, hjr, e1, e2⟩ := R.eraseP_split hj
  obtain ⟨c1, c2⟩ := (R.cur_join hjr.1).1 hc
  rw [proof_rpsupp R hjr] at hr
  exact ⟨r₁, r₂, hjr, e1, e2, c1, c2, Finset.union_subset_left hr, Finset.union_subset_right hr⟩

theorem proof_raPart_fork : (raPart R T).Fork :=
  fun {Γ l Post P Q F φ γ c d} hP hc hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change eraseL R q ∈ _ at hq
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨_, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show RSafeP R Post D V _ q
  unfold RSafeP
  refine RAV.proof_rSafeD_fork hs hVD ((R.rPrecise_semUp T.sem).2 (hP hne)) (pc := r₁) (pp := r₂)
    ⟨e1 ▸ hq₁, c1⟩ hjr fun a ha => ⟨?_, fun pp' hpp => ?_⟩
  · -- the child
    have h0 : RSafeP R _ (insert a D) V c (r₁, Obs.obs Q.lv ∅) :=
      hc (V, (r₁, Obs.obs Q.lv ∅))
        (by
          show ((R.eraseP r₁, Obs.obs Q.lv ∅) : LPart 𝔸 W T.Fml) ∈ _
          rw [e1]
          exact ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none), ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩,
            join_obsD16 q₁.1 _⟩, hne⟩)
        (insert a D) (hD.trans (Finset.subset_insert a D))
        ⟨c1, hVD.trans (Finset.subset_insert a D), hr₁D.trans (Finset.subset_insert a D)⟩
    have h1 : RAV.RSafeD R.MR (R.semUp T.sem)
        (R.upQ fun _ => postP ((LTyRD16.arr .unit ((obsAnyD16 T (.unit :: Γ)).star Q.wk.assn) φ).at γ)
          (Obs.obs Q.lv ∅))
        (RAV.stopPost (R.semUp T.sem) (Q.at γ)) (insert a D) V c r₁ :=
      RAV.RSafeD.conseq h0 (fun _ => subset_rfl) fun _ _ hy => hy.1.elim
    refine RAV.RSafeD.bind (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _) h1 fun D' x V' p' _ _ hV' hm => ?_
    obtain ⟨⟨O', e, pq, ⟨he, -⟩, ⟨hpq, -⟩, hj'⟩, hcur'⟩ := hm
    have hp' : R.eraseP p' = pq.1 := by
      have h2 : Join e.1 pq.1 (R.eraseP p') := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    rw [Tree.stopT_eq]
    refine RAV.proof_rSafeD_stop ?_ hV' ⟨?_, hcur'⟩
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · show R.eraseP p' ∈ T.sem (Q.at γ)
      rw [hp']
      exact hpq
  · -- the parent
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_consD16 (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [proof_rpsupp R hpp, supp_hdl]
      exact Finset.union_subset (hr₂D.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handleD16 (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [val_var_zD16, T.tidN.nm_of]
    have hpe : Join f.1 (hdl W a (Q.at γ)) (R.eraseP pp') := by
      have := R.eraseP_join hpp
      rwa [e2, R.eraseP_hdl] at this
    have this : RSafeP R Post (insert a D) V (d a) (pp', f.2) :=
      hr a (V, (pp', f.2))
        ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_noneD16 (join_comm hpe) f.2⟩ (insert a D) hsub
        ⟨(R.cur_join hpp.1).2 ⟨c2, R.cur_emp V⟩, hVD.trans (Finset.subset_insert a D), hppD⟩
    rw [hq2]
    exact this

/-- The names of a view and of a part that arrives at another view, with the names known. -/
private theorem kn_arrive {V Va : RA.View 𝔸} {D : Finset 𝔸} {r pq p' : Part 𝔸 Mem T.Fml}
    (c2 : R.Cur V r.1) (hVD : supp (𝔸 := 𝔸) V ⊆ D) (hrD : supp (𝔸 := 𝔸) r ⊆ D)
    (hpq : R.Cur Va pq.1) (hp' : Join r pq p') :
    R.Cur (V ⊔ Va) p'.1 ∧ supp (𝔸 := 𝔸) (V ⊔ Va) ⊆ D ∪ supp pq ∪ supp Va ∧
      supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pq ∪ supp Va := by
  refine ⟨(R.cur_join hp'.1).2 ⟨R.cur_mono c2 (RA.View.le_sup_left V Va),
    R.cur_mono hpq (RA.View.le_sup_right V Va)⟩, ?_, ?_⟩
  · refine (RA.View.supp_sup_subset V Va).trans (Finset.union_subset ?_ Finset.subset_union_right)
    exact hVD.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  · rw [proof_rpsupp R hp']
    exact Finset.union_subset (hrD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)

theorem proof_raPart_join : (raPart R T).Join :=
  fun {Γ l Post Q F v γ c} hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change eraseL R q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join r₂ (hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hjr
    rw [R.eq_hdl_of_eraseP (e1.trans hq₁)] at this
    exact join_comm this
  show RSafeP R Post D V _ q
  unfold RSafeP
  refine RAV.proof_rSafeD_join hs hVD hj1 fun Va pq hpq p' hp' => ?_
  have hpe : Join f.1 (R.eraseP pq) (R.eraseP p') := by
    have := R.eraseP_join hp'
    rwa [e2] at this
  have this : RSafeP R Post (D ∪ supp pq ∪ supp Va) (V ⊔ Va) c (p', f.2) :=
    hr (V ⊔ Va, (p', f.2))
      ⟨(R.eraseP pq, Obs.none), f, ⟨hpq.1, rfl⟩, hf, join_noneD16 (join_comm hpe) f.2⟩
      (D ∪ supp pq ∪ supp Va) (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (kn_arrive c2 hVD hr₂D hpq.2 hp')
  rw [hq2]
  exact this

theorem proof_raPart_detach : (raPart R T).Detach :=
  fun {Γ l Post Q F v γ c} he hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change eraseL R q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join r₂ (hdl Mem (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hjr
    rw [R.eq_hdl_of_eraseP (e1.trans hq₁)] at this
    exact join_comm this
  show RSafeP R Post D V _ q
  unfold RSafeP
  refine RAV.proof_rSafeD_detach hs hVD hj1 (fun Va pq hpq => R.eq_emp_of_eraseP (he _ hpq.1)) ?_
  have this : RSafeP R Post D V c (r₂, f.2) :=
    hr (V, (r₂, f.2))
      (by
        show ((R.eraseP r₂, f.2) : LPart 𝔸 W T.Fml) ∈ F.sat γ
        rw [e2]
        exact hf)
      D hD ⟨c2, hVD, hr₂D⟩
  rw [hq2]
  exact this

theorem proof_raPart_newlock {tot : Prop} : (raPart R T).Newlock tot :=
  fun {Γ l Post Rf F γ d} hR _ hr ρ hq D hD hs hK => by
  obtain ⟨V, q⟩ := ρ
  obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
  change eraseL R q ∈ _ at hq
  have hne : ((Rf.assn.star F).sat γ).Nonempty := ⟨_, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
  have hq2 : q.2 = f.2 := by
    have : Join q₁.2 f.2 q.2 := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show RSafeP R Post D V _ q
  unfold RSafeP
  refine RAV.proof_rSafeD_newlock hs hVD ((R.rPrecise_semUp T.sem).2 (hR hne)) (pR := r₁) (p₀ := r₂)
    ⟨e1 ▸ hq₁, c1⟩ hjr fun ℓ hl p' hp' => ?_
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_consD16 (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [proof_rpsupp R hp', supp_cell]
    exact Finset.union_subset (hr₂D.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((Rf.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (Rf.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockAD16 1 one_pos (le_refl 1) (.var .z) Rf.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR hne⟩
    show cell W ℓ (LCell.full false (Rf.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, Rf.at γ, one_pos, le_refl 1⟩
    rw [val_var_zD16, T.lckN.nm_of]
    rfl
  have hpe : Join f.1 (cell W ℓ (LCell.full false (Rf.at γ))) (R.eraseP p') := by
    have := R.eraseP_join hp'
    rwa [e2, R.eraseP_cell] at this
  have this : RSafeP R Post (insert ℓ D) V (d ℓ) (p', f.2) :=
    hr ℓ (V, (p', f.2))
      ⟨(cell W ℓ (LCell.full false (Rf.at γ)), Obs.none), f, hc, hf,
        join_noneD16 (join_comm hpe) f.2⟩
      (insert ℓ D) hsub
      ⟨(R.cur_join hp'.1).2 ⟨c2, R.cur_emp V⟩, hVD.trans (Finset.subset_insert ℓ D), hp'D⟩
  rw [hq2]
  exact this

theorem proof_raPart_acquire {tot : Prop} : (raPart R T).Acquire tot :=
  fun {Γ l Post Rf F v m O x hx hx' γ c} _ hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change eraseL R q ∈ _ at hq
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₀⟩, hf, hj⟩ := hq
    -- the part of the obligation token and of the cell
    have h11 : q₁.1 = cellAtD16 x hx hx' false v Rf γ := by
      have := hj₀.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hjo : Join q₁.2 f.2 q.2 := hj.2
    have hf2 : f.2 = Obs.none := by
      have := hjo
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hjo
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
    have er₁ : r₁ = cell Mem (T.lckN.nm (I.val v γ)) ⟨x, false, Rf.at γ, hx, hx'⟩ :=
      R.eq_cell_of_eraseP (e1.trans h11)
    have hj1 : Join r₂ (cell Mem (T.lckN.nm (I.val v γ)) ⟨x, false, Rf.at γ, hx, hx'⟩) q.1 := by
      have := hjr
      rw [er₁] at this
      exact join_comm this
    rw [er₁] at hr₁D
    show RSafeP R Post D V _ q
    unfold RSafeP
    refine RAV.proof_rSafeD_acquire hs hVD (cl := ⟨x, false, Rf.at γ, hx, hx'⟩) rfl hj1
      fun Vl pR hpR p₁ p' h1 h2 => ?_
    have hp₁D : supp (𝔸 := 𝔸) p₁ ⊆ D := by
      rw [proof_rpsupp R h1, proof_supp_rcell_setHeld]
      exact Finset.union_subset hr₂D hr₁D
    have hc₁ : R.Cur V p₁.1 := (R.cur_join h1.1).2 ⟨c2, R.cur_emp V⟩
    have h1e : Join f.1 (cellAtD16 x hx hx' true v Rf γ) (R.eraseP p₁) := by
      have := R.eraseP_join h1
      rwa [e2, R.eraseP_cell] at this
    have h2e : Join (R.eraseP p₁) (R.eraseP pR) (R.eraseP p') := R.eraseP_join h2
    obtain ⟨bc, h3, h4⟩ := join_assoc h1e h2e
    -- `p'` is the part of the lock, the held cell and the frame
    have hmem : ((R.eraseP p', Obs.obs m (insert Rf.lv O)) : LPart 𝔸 W T.Fml) ∈
        ((((obsAD16 T Γ m (insert Rf.lv O)).star Rf.assn).star (heldAD16 x hx hx' v Rf)).star F).sat γ :=
        by
      refine ⟨(bc, Obs.obs m (insert Rf.lv O)), f, ⟨(R.eraseP pR, Obs.obs m (insert Rf.lv O)),
        (cellAtD16 x hx hx' true v Rf γ, Obs.none),
        ⟨(emp, Obs.obs m (insert Rf.lv O)), (R.eraseP pR, Obs.none),
          ⟨rfl, rfl⟩, ⟨hpR.1, rfl⟩, join_obsD16 (R.eraseP pR) _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m (insert Rf.lv O)) f.2 (Obs.obs m (insert Rf.lv O))
        rw [hf2]
        exact Obs.join_none_right _
    have this : RSafeP R Post (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) c
        (p', Obs.obs m (insert Rf.lv O)) :=
      hr (V ⊔ Vl, (p', Obs.obs m (insert Rf.lv O))) hmem (D ∪ supp pR ∪ supp Vl)
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (kn_arrive hc₁ hVD hp₁D hpR.2 h2)
    rw [hq2, ← postP_set Post (Obs.obs m O) (insert Rf.lv O)]
    exact this

theorem proof_raPart_release {tot : Prop} : (raPart R T).Release tot :=
  fun {Γ l Post Rf F v m O x hx hx' γ c} _ hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change eraseL R q ∈ _ at hq
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ :=
      hq
    have h21 : q₂.1 = qR.1 := by
      have := hj₀.1
      rw [ho1] at this
      exact join_func this (join_comm (join_emp _))
    have h22 : q₂.2 = Obs.obs m O := by
      have := hj₀.2
      rw [ho2, hR2] at this
      exact join_func this (Obs.join_none_right _)
    have h12 : q₁.2 = Obs.obs m O := by
      have := hj₁.2
      rw [h22, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hjo : Join q₁.2 f.2 q.2 := hj.2
    have hf2 : f.2 = Obs.none := by
      have := hjo
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m O := by
      have := hjo
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    -- the erasure of `q.1` is the part of the lock, the frame, and the held cell
    have hjR : Join qR.1 (cellAtD16 x hx hx' true v Rf γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAtD16 x hx hx' true v Rf γ) (R.eraseP q.1) := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    -- the RA part over it
    obtain ⟨s₀, sc, hjs, es₀, esc, cs₀, -, hs₀D, hscD⟩ := Kn.proof_split hcur hqD h6
    have hsc : sc = cell Mem (T.lckN.nm (I.val v γ)) ⟨x, true, Rf.at γ, hx, hx'⟩ :=
      R.eq_cell_of_eraseP esc
    rw [hsc] at hjs hscD
    obtain ⟨sR, sf, hjf, eR, ef, cR, cf, -, hsfD⟩ :=
      Kn.proof_split (R := R) cs₀ hs₀D (es₀.symm ▸ h5)
    show RSafeP R Post D V _ q
    unfold RSafeP
    refine RAV.proof_rSafeD_release hs hVD (cl := ⟨x, true, Rf.at γ, hx, hx'⟩) rfl
      ((R.rPrecise_semUp T.sem).2 hc3) hjs ⟨eR ▸ hR1, cR⟩ hjf fun p' hp' => ?_
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      rw [proof_rpsupp R hp', proof_supp_rcell_setHeld]
      exact Finset.union_subset hsfD hscD
    have hpe : Join f.1 (cellAtD16 x hx hx' false v Rf γ) (R.eraseP p') := by
      have := R.eraseP_join hp'
      rwa [ef, R.eraseP_cell] at this
    have hmem : ((R.eraseP p', Obs.obs m (O.erase Rf.lv)) : LPart 𝔸 W T.Fml) ∈
        (((obsAD16 T Γ m (O.erase Rf.lv)).star (lockAD16 x hx hx' v Rf)).star F).sat γ := by
      refine ⟨(cellAtD16 x hx hx' false v Rf γ, Obs.obs m (O.erase Rf.lv)), f,
        ⟨(emp, Obs.obs m (O.erase Rf.lv)), (cellAtD16 x hx hx' false v Rf γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obsD16 _ _⟩, hf, join_comm hpe, ?_⟩
      show Join (Obs.obs m (O.erase Rf.lv)) f.2 (Obs.obs m (O.erase Rf.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have this : RSafeP R Post D V c (p', Obs.obs m (O.erase Rf.lv)) :=
      hr (V, (p', Obs.obs m (O.erase Rf.lv))) hmem D hD
        ⟨(R.cur_join hp'.1).2 ⟨cf, R.cur_emp V⟩, hVD, hp'D⟩
    rw [hq2, ← postP_set Post (Obs.obs m O) (O.erase Rf.lv)]
    exact this

theorem proof_raPart_destroy : (raPart R T).Destroy :=
  fun {Γ l Post Rf F v γ c} hr ρ hq D hD hs hK => by
    obtain ⟨V, q⟩ := ρ
    obtain ⟨hcur, hVD, hqD⟩ : R.Cur V q.1.1 ∧ supp (𝔸 := 𝔸) V ⊆ D ∧ supp (𝔸 := 𝔸) q.1 ⊆ D := hK
    change eraseL R q ∈ _ at hq
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    obtain ⟨r₁, r₂, hjr, e1, e2, c1, c2, hr₁D, hr₂D⟩ := Kn.proof_split hcur hqD hj.1
    have hq2 : q.2 = f.2 := by
      have : Join q₁.2 f.2 q.2 := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hj1 : Join r₂ (cell Mem (T.lckN.nm (I.val v γ)) (LCell.full false (Rf.at γ))) q.1 := by
      have := hjr
      rw [R.eq_cell_of_eraseP (e1.trans hq₁)] at this
      exact join_comm this
    show RSafeP R Post D V _ q
    unfold RSafeP
    refine RAV.proof_rSafeD_destroy hs hVD hj1 fun Vl pR hpR p' hp' => ?_
    have hpe : Join f.1 (R.eraseP pR) (R.eraseP p') := by
      have := R.eraseP_join hp'
      rwa [e2] at this
    have this : RSafeP R Post (D ∪ supp pR ∪ supp Vl) (V ⊔ Vl) c (p', f.2) :=
      hr (V ⊔ Vl, (p', f.2))
        ⟨(R.eraseP pR, Obs.none), f, ⟨hpR.1, rfl⟩, hf, join_noneD16 (join_comm hpe) f.2⟩
        (D ∪ supp pR ∪ supp Vl)
        (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (kn_arrive c2 hVD hr₂D hpR.2 hp')
    rw [hq2]
    exact this

end Rules

end Ref

end SSA
