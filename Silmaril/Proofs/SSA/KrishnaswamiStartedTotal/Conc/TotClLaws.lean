module

public import Silmaril.SSA.KrishnaswamiStartedTotal.Conc.TotClLaws.Defs
public import Silmaril.SSA.KrishnaswamiStartedTotal.Thread.PoolTotClLaws.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.StepTot.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.ThreadTot.Thms
public import Silmaril.SSA.Krishnaswami.Ref.Spawn.Thms

/-!
**Neel Krishnaswami**, SSA-v2, `lean/SSA/SC/Conc/TotClLaws.lean` at `5f8fd950`.
See the [notice](../../../../../NOTICES/KrishnaswamiSSA/README.md) and
[version guide](../../../../../docs/ssa/ssa-v2/krishnaswami-started-total.md).
-/

public section

namespace SSA.V5f8fd950.Ref

open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open _root_.SSA.Ref
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {l : S.LTy}

theorem _root_.SSA.V5f8fd950.SC.SafePTCl.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {Post : PostL T l}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : V5f8fd950.SC.SafePTCl Post D c q m O)
    {F : Set (LPart 𝔸 W T.Fml)} (hf : f ∈ F) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    V5f8fd950.SC.SafePTCl (fun e => SepAlg.star (Post e) F) D c qf m O := by
  refine V5f8fd950.SC.Pool.TotCl.conseq (V5f8fd950.SC.Pool.TotCl.frame hW1 T.sem_smul h (f := f.1) (pf := qf.1) hj.1)
    (fun O' _ y hy => ?_) fun _ _ => subset_rfl
  obtain ⟨p, hp, hO, hnone⟩ := hy
  show _ ∈ SepAlg.star (Post y.1) F ∧ _
  rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hO' : O' = O := hnone h1
    refine ⟨⟨(p, q.2.set O'), f, hO, hf, hp, ?_⟩, fun _ => hO'⟩
    show Join (q.2.set O') f.2 (qf.2.set O')
    have hfa : f.2.Allows m O := h2 ▸ ha
    rw [h1, h2, hO', hfa.set_self]
    exact Obs.join_none_left _
  · refine ⟨⟨(p, q.2.set O'), f, hO, hf, hp, ?_⟩, fun hn => hnone (h2 ▸ hn)⟩
    show Join (q.2.set O') f.2 (qf.2.set O')
    rw [h1, h2]
    exact Obs.join_none_right _

theorem proof_scTotCl_knMono : (scTotCl T).KnMono := fun h hK => hK.trans h

theorem proof_scTotCl_ret : (scTotCl T).Ret := fun {_ Post _ e q} he _ hq m O ha => by
  refine V5f8fd950.SC.Pool.TotCl.ret (fun _ _ _ _ => subset_rfl) (Machine.supports_ret_of_supp he)
    ⟨?_, fun _ => rfl⟩
  show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ Post e
  rw [ha.set_self]
  exact hq

theorem proof_scTotCl_cons : (scTotCl T).Cons := fun hP h m O ha =>
  V5f8fd950.SC.Pool.TotCl.conseq (h m O ha) (fun _ _ y ⟨hy, h2⟩ => ⟨hP y.1 hy, h2⟩) fun _ _ => subset_rfl

theorem proof_scTotCl_frame (hW1 : NomSepAlg.W1 𝔸 W) : (scTotCl T).Frame := fun h hq hqD m O ha => by
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact V5f8fd950.SC.SafePTCl.proof_frame hW1
    (h q₁ hq₁ ((supp_left_of_join hW1 hj).trans hqD) m O (ha.left hj.2)) hf hj ha

theorem proof_scTotCl_forget_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) :
    (scTotCl T).Forget := fun {_ Post D D' c q} hP hc hDD hq h m O ha => by
  have e : D' = D ∪ D' := (Finset.union_eq_right.2 hDD).symm
  have h' : V5f8fd950.SC.SafePTCl Post (D ∪ D') c q m O := e ▸ h m O ha
  exact V5f8fd950.SC.Pool.TotCl.conseq
    (V5f8fd950.SC.Pool.TotCl.forget_names hW1 (Model.mt_equivariant hE) T.sem_smul
      (fun O' => supports_postPT hP q.2 O O') hc hq h')
    (fun _ _ _ hy => hy.1) fun _ _ => subset_rfl

section Model

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
  (hL : ∀ a, I.mach.LocalAct a)

include hE hI hW1 hL

theorem proof_totCl_foldP {Post : PostL T l} {o : Obs} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {p : Part 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : I.Mt.SafeDTFRev True T.sem T.lvl (V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl)
      (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O) :
    V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O' _ => postPT Post o O O') (fun _ _ => ∅) D c p m O :=
  V5f8fd950.SC.Pool.TotCl.fold hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ _ => subset_rfl) (fun _ _ _ _ => subset_rfl) h

theorem proof_scTotCl_seq : (scTotCl T).Seq :=
  fun {_ _ _ Post _ D _ d q} hd _ hsD hq hc hk m O ha => by
    refine V5f8fd950.SC.Pool.TotCl.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul hd hsD (V5f8fd950.SC.Pool.TotCl.names hW1 hq (hc m O ha))
      fun O' D' x p' hDD hx hm => ?_
    obtain ⟨⟨hO, hnone⟩, hp'⟩ := hm
    have : V5f8fd950.SC.SafePTCl Post D' (d x) (p', q.2.set O') m O' :=
      hk x (p', q.2.set O') D' hDD (Machine.supp_subset_of_supports_ret hx) hp' hO m O'
        (ha.set O')
    exact V5f8fd950.SC.Pool.TotCl.conseq this (fun O'' _ => postPT_set_subset Post q.2 hnone O'')
      fun _ _ => subset_rfl

theorem proof_scTotCl_loopT : (scTotCl T).LoopT :=
  fun {N _ k k' K M} ρ hρ hwf {s D b e q n₀} hb hK hM hsD hbody he hqD hq m O₀ ha => by
    have hE' := Model.mt_equivariant (I := I) hE

    let J : N → PostT 𝔸 W T.Fml (I.lab k') := fun n O' D' =>
      {y | (∃ π : FinPerm 𝔸, ((y.2, q.2.set O') : LPart 𝔸 W T.Fml) ∈ M (π • n) y.1) ∧
        (q.2 = Obs.none → O' = O₀) ∧ supp y.2 ⊆ D'}

    have hloop : V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (Machine.namesPostT (postPT K q.2 O₀))
        (fun _ _ => ∅) D (Tree.dagger b e) q.1 m O₀ := by
      have hJ₀ : (e, q.1) ∈ J n₀ O₀ D := by
        refine ⟨⟨1, ?_⟩, fun _ => rfl, hqD⟩
        show ((q.1, q.2.set O₀) : LPart 𝔸 W T.Fml) ∈ M ((1 : FinPerm 𝔸) • n₀) e
        rw [one_smul, ha.set_self]
        exact hq
      refine V5f8fd950.SC.Pool.TotCl.dagger hW1 (Model.mt_persAct hL hW1) hE' (Model.mt_noInvent hI hW1)
        T.sem_smul (r := ρ) hwf (c := b) (sc := s) hb
        (Q := Machine.namesPostT (postPT K q.2 O₀)) (J := J)
        (Sp := fun _ _ => ∅) (m := m) (fun _ _ _ h12 _ hy => ⟨hy.1, hy.2.trans h12⟩) ?_
        (n := n₀) (D := D) (x := e) (p := q.1) (O := O₀) hsD
        (Machine.supports_ret_of_supp he) hJ₀
      intro n O' D' x p hsc hx hm
      obtain ⟨⟨π, hπ⟩, hnone, hp⟩ := hm
      have hxD : supp x ⊆ D' := Machine.supp_subset_of_supports_ret hx

      have h1 : V5f8fd950.SC.SafePTCl (l := .prod k k')
          (Sum.elim K fun y => {q' | ∃ n', ρ n' (π • n) ∧ q' ∈ M n' y})
          (D' ∪ supp (π • n)) (b x) (p, q.2.set O') m O' :=
        hbody (π • n) x (p, q.2.set O') D' hsc hxD hp hπ m O' (ha.set O')

      let Q₀ : Finset ℕ → Set ((I.lab k ⊕ I.lab k') × Part 𝔸 W T.Fml) := fun O'' =>
        sumPost (postPT K q.2 O₀ O'')
          {y | (∃ n', ρ n' n ∧ ∃ π' : FinPerm 𝔸,
            ((y.2, q.2.set O'') : LPart 𝔸 W T.Fml) ∈ M (π' • n') y.1) ∧
            (q.2 = Obs.none → O'' = O₀)}
      have h2 : V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (fun O'' _ => Q₀ O'') (fun _ _ => ∅)
          (D' ∪ supp (π • n)) (b x) p m O' := by
        refine V5f8fd950.SC.Pool.TotCl.conseq h1 (fun O'' _ y hy => ?_) fun _ _ => subset_rfl
        obtain ⟨hy1, hy2⟩ := hy
        rw [Obs.set_set] at hy1
        have hn' : q.2 = Obs.none → O'' = O₀ := fun ho =>
          (hy2 (Obs.set_eq_none.2 ho)).trans (hnone ho)
        obtain ⟨z, p'⟩ := y
        cases z with
        | inl a => exact ⟨hy1, hn'⟩
        | inr b =>
          obtain ⟨m', hm', hw⟩ := hy1
          refine ⟨⟨π⁻¹ • m', ?_, π, ?_⟩, hn'⟩
          · have := hρ π⁻¹ _ _ hm'
            rwa [inv_smul_smul] at this
          · rw [smul_inv_smul]
            exact hw
      have hQ₀ : ∀ O'', Supports (↑D' : Set 𝔸) (Q₀ O'') := fun O'' =>
        supports_set fun σ hσ y hy => by
          obtain ⟨z, p'⟩ := y
          cases z with
          | inl a =>
            exact Supports.smul_mem (supports_postPT hK q.2 O₀ O'') (fun a ha => hσ a (hsc ha))
              (p := (a, p')) hy
          | inr b =>
            obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy
            refine ⟨⟨n', hn', σ * π', ?_⟩, hno⟩
            have := hM σ (fun a ha => hσ a (hsc ha)) (π' • n') b _ hw
            rw [mul_smul]
            exact this
      have h3 := V5f8fd950.SC.Pool.TotCl.forget_names hW1 hE' T.sem_smul hQ₀
        (supports_mono (Finset.union_subset hsc hxD) (hb.apply x)) hp h2
      refine V5f8fd950.SC.Pool.TotCl.conseq h3 (fun O'' D'' y hy => ?_) fun _ _ => subset_rfl
      obtain ⟨hy1, hy2⟩ := hy
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a => exact ⟨hy1, hy2⟩
      | inr b =>
        obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy1
        exact ⟨n', hn', ⟨π', hw⟩, hno, hy2⟩
    exact V5f8fd950.SC.Pool.TotCl.conseq hloop (fun _ _ _ hy => hy.1) fun _ _ => subset_rfl

theorem proof_safe_stepTCl {Post : PostL T l} {A : S.Ty} {a : I.sig.Act} {d : I.ty A → T.Tr (I.lab l)}
    {P' : I.ty A → Set (LPart 𝔸 W T.Fml)} {F : CAssn T Γ} (γ : I.env Γ)
    (j : I.sig.R a → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Tree.op a : I.T (I.sig.R a)))
    (hA : Machine.Acts (Machine.TLocal (TyDen I.base) I.mach)
      (Tree.op a : I.T (I.sig.R a)))
    {Pre : Set W} {Qs : Set (I.sig.R a × W)} (hT : I.M.TripleTotal (Tree.op a) Pre Qs)
    (hQs : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) Qs)
    (hlink : ∀ x h, (x, h) ∈ Qs → ∀ f ∈ F.sat γ, ∀ qf : LPart 𝔸 W T.Fml,
      Join (stPart T h) f qf → qf ∈ P' (j x))
    (hds : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d)
    (hr : ∀ x : I.ty A, ∀ q ∈ P' x, ∀ D : Finset 𝔸,
      supp ((γ, x) : I.env (A :: Γ)) ⊆ D → supp q.1 ⊆ D → ∀ (m : WithTop ℕ) (O : Finset ℕ),
      q.2.Allows m O → V5f8fd950.SC.SafePTCl Post D (d x) q m O)
    {h : W} (hh : h ∈ Pre) {f q : LPart 𝔸 W T.Fml}
    (hf : f ∈ F.sat γ) (hjq : Join (stPart T h) f q) {D : Finset 𝔸} (hD : supp γ ⊆ D)
    (hqD : supp q.1 ⊆ D) {m : WithTop ℕ} {O : Finset ℕ} (ha : q.2.Allows m O) :
    V5f8fd950.SC.SafePTCl Post D
      (Tree.bind (Tree.thrF (𝔸 := 𝔸) (Fml := T.Fml) (Tree.op a : I.T (I.sig.R a)))
        fun x => d (j x)) q m O := by
  have hs : I.Mt.Safe {emp} D (Tree.op a) h (fun _ => Qs) :=
    Model.safe_mt hA
      (Machine.Triple.safe hW1 (fun _ h => h.persAct hW1) hA hT.1 hQs (supports_mono hD hc) hD hh)
  have e0 : supp (𝔸 := 𝔸) q.1 = supp ((h, emp) : Part 𝔸 W T.Fml) ∪ supp f.1 :=
    part_W1 hW1 _ _ _ hjq.1
  rw [e0] at hqD
  let Q₀ : Finset ℕ → Set (I.sig.R a × Part 𝔸 W T.Fml) := fun O' =>
    {y | O' = O ∧ y.2.2 = emp ∧ (y.1, y.2.1) ∈ Qs}
  have hQ₁ : ∀ O', Supports (↑D : Set 𝔸) (Q₀ O') := fun O' =>
    supports_set fun π hπ y hy => ⟨hy.1, (congrArg (π • ·) hy.2.1).trans (NomSepAlg.smul_emp π),
      Supports.smul_mem hQs (fun a ha => hπ a (hD ha)) (p := (y.1, y.2.1)) hy.2.2⟩
  have h0 : I.Mt.SafeDTotRev True T.sem T.lvl (fun O' _ => Q₀ O') (fun _ _ => ∅) D
      (Tree.thrF (Tree.op a)) ((h, emp) : Part 𝔸 W T.Fml) m O :=
    Machine.Safe.safeDTot_opRev (tot := True) (sem := T.sem) (lvl := T.lvl) hs
      (fun _ g w hjw he => (hT.2 h hh g w hjw).2 (Machine.blocked_op_iff.2 (I.mt_sub.step_some he)))
      (emp : Tok 𝔸 T.Fml) (fun _ _ => ∅) m O
  have h1 := Machine.SafeDTotRev.names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
    (S₀ := fun _ => ∅) hQ₁ (fun _ => supports_emptyParts _)
    (Tree.thrF_supports (supports_mono hD hc)) (Finset.union_subset_left hqD) h0
  have h2 := Machine.SafeDTotRev.frame h1 hjq.1
  have h2' : V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl (Machine.framePostT (Machine.namesPostT Q₀) f.1)
      (fun _ _ => ∅) D (Tree.thrF (Tree.op a)) q.1 m O :=
    V5f8fd950.SC.Pool.TotCl.of_safeDTot (fun _ _ _ h12 _ ⟨p, hjp, hp⟩ => ⟨p, hjp, hp.1, hp.2.trans h12⟩)
      (fun _ _ _ _ => subset_rfl)
      (Machine.SafeDTotRev.conseq h2 (fun _ _ => subset_rfl) fun _ _ y hy => by
        obtain ⟨p, -, hp⟩ := hy
        exact hp.1)
  have hjs : ∀ x, supp (𝔸 := 𝔸) (j x) ⊆ supp x := fun x =>
    supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  have hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => d (j x) := fun π hπ x => by
    show π • d (j x) = d (j (π • x))
    rw [hds π hπ, hj]
  unfold V5f8fd950.SC.SafePTCl
  refine V5f8fd950.SC.Pool.TotCl.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW1) T.sem_smul hd hD h2' fun O' D' x p' hDD hx hm => ?_
  obtain ⟨p, hp, ⟨hO, hτ, hm⟩, hpD⟩ := hm
  have hO' : O' = O := hO
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ D' := by
    rw [part_W1 hW1 _ _ _ hp]
    exact Finset.union_subset hpD ((Finset.union_subset_right hqD).trans hDD)
  have hp' : Join ((p.1, emp) : Part 𝔸 W T.Fml) f.1 p' := by
    have e : p = (p.1, emp) := Prod.ext rfl hτ
    rw [← e]
    exact hp
  have hsub : supp (𝔸 := 𝔸) ((γ, j x) : I.env (A :: Γ)) ⊆ D' :=
    (Finset.subset_of_eq (supp_cons γ (j x))).trans
      (Finset.union_subset (hD.trans hDD) ((hjs x).trans (Machine.supp_subset_of_supports_ret
        hx)))
  have this : V5f8fd950.SC.SafePTCl Post D' (d (j x)) (p', q.2) m O :=
    hr (j x) (p', q.2) (hlink x p.1 hm f hf (p', q.2) ⟨hp', hjq.2⟩) D' hsub hp'D m O ha
  rw [hO']
  exact this

omit hE hI hW1 hL in
private theorem supports_actPostCl {f : S.EOp} (sp : Spec I.toInterpretation f) (fr : Prop)
    (v : Tm S .pure Γ (S.esrc f)) (e : Tm S .pure Γ sp.G) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ sp.post (I.val v γ) (I.val e γ) q.1 ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} := by
  refine supports_set fun π hπ q hq => ⟨?_, fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have := sp.post_smul π _ _ q.1 q.2 hq.1
  rwa [← I.val_smul, ← I.val_smul, smul_eq_of_fixes_supp hπ] at this

theorem proof_scTotCl_opAt {f : S.EOp} (sp : Spec I.toInterpretation f) {fr : Prop}
    (hsp : sp.Valid fr) : (scTotCl T).OpAt sp fr :=
  fun {Γ l Post} v e {F γ d} hds hr (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hT : I.M.TripleTotal _ _ _ := (holds_act hI hW1 (m := .tot) sp hsp (ro := False)
    (det := False) False.elim False.elim (I.val v γ) (I.val e γ) (D₀ := supp γ)
    (Finset.union_subset (supp_val v γ) (supp_val e γ))).1
  show V5f8fd950.SC.SafePTCl Post D _ q m O
  exact proof_safe_stepTCl hE hI hW1 hL
    (P' := fun x => {q | q ∈ ((liftA T (sp.postAt v e)).star F.wk).sat (γ, x) ∧
      (fr → Disjoint (supp (𝔸 := 𝔸) x) (supp γ))})
    γ id (fun _ _ => rfl) (supports_act v γ)
    (Machine.Acts.op (.base ⟨f, I.val v γ⟩ (hL _))) hT (supports_actPostCl sp fr v e γ)
    (fun x h hx g hg qf hj => by exact ⟨⟨stPart T h, g, ⟨hx.1, rfl, rfl⟩, hg, hj⟩, hx.2⟩)
    hds (fun x q hq D hD hqD => hr x hq.2 q hq.1 D hD hqD) hpre hf hjq hD hqD ha

theorem proof_scTotCl_op {Sg : Specs I.toInterpretation}
    (hSg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) : Specified.Ref.SafeRel.Op (scTotCl T) Sg.lift :=
  fun f => (SafeRel.opXAt_lift_iff _ _ _).2
    (proof_scTotCl_opAt hE hI hW1 hL (Sg.sp f) (hSg f))

theorem proof_scTotCl_observe : (scTotCl T).Observe :=
  fun {Γ l Post A P F} e {γ d} hfun _ hds hr (q : LPart 𝔸 W T.Fml) hq D hD hqD m O ha => by
  change q ∈ _ at hq
  have hne : (((liftA T (P.subst e)).star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f', ⟨hpre, htok, hobs⟩, hf, hjq⟩ := hq
  have e1 : q₁ = stPart T q₁.1.1 := Prod.ext (Prod.ext rfl htok) hobs
  rw [e1] at hjq
  have hPe : (P.subst e).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w hw => ⟨w, emp, hw, trivial, join_emp w⟩
  have hT := (triple_observe (M₀ := I.mach) (El := TyDen I.base) hW1 (hfun hne) (I.val e γ)
    ((P.subst e).supports γ) hPe)
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸)
      {q : I.ty A × W | q.2 ∈ (P.subst e).sat γ ∧ q.1 = I.val e γ} := by
    refine supports_set fun π hπ q hq => ⟨Supports.smul_mem ((P.subst e).supports γ) hπ hq.1, ?_⟩
    show π • q.1 = I.val e γ
    rw [hq.2, ← I.val_smul, smul_eq_of_fixes_supp hπ]
  show V5f8fd950.SC.SafePTCl Post D _ q m O
  exact proof_safe_stepTCl hE hI hW1 hL
    (P' := fun x => (((liftA T (P.subst e)).star F).wk.and (Assn.eqTop e)).sat (γ, x)) γ id
    (fun _ _ => rfl) (supports_observe P γ)
    (Machine.Acts.op (.observe (P.fam γ) (hfun hne))) hT hQ
    (fun x h hx g hg qf hj => by
      obtain ⟨hh, hx⟩ := hx
      have hx' : x = I.val e γ := hx
      exact ⟨⟨stPart T h, g, ⟨hh, rfl, rfl⟩, hg, hj⟩, hx'.trans (T.val_eq e γ).symm⟩)
    hds (fun x q hq D hD hqD => hr x q hq D hD hqD) hpre hf hjq hD hqD ha

theorem proof_scTotCl_fork : (scTotCl T).ForkT :=
  fun {Γ l Post P Q F φ γ c d} hP hH hc hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  have hne : ((P.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hq₁D : supp (𝔸 := 𝔸) q₁.1 ⊆ D := Finset.union_subset_left hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show V5f8fd950.SC.SafePTCl Post D _ q _ _
  unfold V5f8fd950.SC.SafePTCl
  refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_forkRev hs (hP hne) hq₁ hj.1 (fun _ => hH hne _ hq₁)
    fun a ha' => ⟨?_, fun pp' hpp => ?_⟩)
  · -- the child
    have h0 := hc (q₁.1, Obs.obs Q.lv ∅) ⟨⟨(emp, Obs.obs Q.lv ∅), (q₁.1, Obs.none),
      ⟨rfl, rfl⟩, ⟨hq₁, rfl⟩, join_obs q₁.1 _⟩, hne⟩ (insert a D)
      (hD.trans (Finset.subset_insert a D))
      (hq₁D.trans (Finset.subset_insert a D)) Q.lv ∅ (Obs.allows_self _ _)
    rw [Q.lvl_at γ]
    refine V5f8fd950.SC.Pool.TotCl.bind hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (sd := ∅) (fun π _ _ => Tree.smul_stopT π)
      (Finset.empty_subset _)
      (V5f8fd950.SC.Pool.TotCl.conseq h0 (fun _ _ => subset_rfl) fun _ _ _ hy => hy.elim)
      fun O' D' x p' _ _ hm => ?_
    obtain ⟨⟨e, pq, ⟨he, heo⟩, ⟨hpq, hpq2⟩, hj'⟩, -⟩ := hm
    have hp' : p' = pq.1 := by
      have h2 : Join e.1 pq.1 p' := hj'.1
      rw [he] at h2
      exact join_func h2 (join_comm (join_emp pq.1))
    have hO' : O' = ∅ := by
      have h2 : Join e.2 pq.2 ((Obs.obs Q.lv ∅).set O') := hj'.2
      rw [heo, hpq2] at h2
      have e2 := join_func h2 (Obs.join_none_right _)
      simp only [Obs.set_obs, Obs.obs.injEq] at e2
      exact e2.2
    rw [Tree.stopT_eq]
    refine V5f8fd950.SC.Pool.TotCl.fold hW1 (Model.mt_persAct hL hW1) (Model.mt_equivariant hE)
      (Model.mt_noInvent hI hW1) T.sem_smul (fun _ _ _ _ => subset_rfl)
      (fun _ _ _ _ => subset_rfl) (Machine.safeDTF_stopRev ?_ ⟨?_, fun _ => hO'⟩)
    · rw [← Tree.stopT_eq]
      exact Tree.supports_stopT _
    · rw [hp']
      exact hpq
  · -- the parent
    have hsub : supp (𝔸 := 𝔸) ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) ⊆ insert a D := by
      refine (Finset.subset_of_eq (supp_cons (A := .base T.tid) γ (T.tidN.of a))).trans ?_
      refine Finset.union_subset (hD.trans (Finset.subset_insert a D)) ((T.tidN.supp_of a).trans ?_)
      exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self a D)
    have hppD : supp (𝔸 := 𝔸) pp' ⊆ insert a D := by
      rw [psupp hW1 hpp, supp_hdl]
      exact Finset.union_subset (hfD.trans (Finset.subset_insert a D))
        (Finset.insert_subset_insert a ((Q.supp_at γ).trans hD))
    have hh : ((hdl W a (Q.at γ), Obs.none) : LPart 𝔸 W T.Fml) ∈
        (handle (.var .z) Q.wk).sat ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)) := by
      refine ⟨?_, rfl⟩
      show hdl W a (Q.at γ) = hdl W (T.tidN.nm (I.val (.var .z)
        ((γ, T.tidN.of a) : I.env (.base T.tid :: Γ)))) (Q.at γ)
      rw [Designated.Ref.val_var_z, T.tidN.nm_of]
    have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr a (pp', f.2)
      ⟨(hdl W a (Q.at γ), Obs.none), f, hh, hf, join_none (join_comm hpp) f.2⟩ (insert a D) hsub
      hppD m O (hq2 ▸ ha)
    rw [hq2]
    exact this

theorem proof_scTotCl_join : (scTotCl T).JoinT :=
  fun {Γ l Post Q F v m₀ O₀ γ c} hb hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨qo, qh, ⟨ho1, ho2⟩, ⟨hh1, hh2⟩, hj₀⟩, hf, hj⟩ := hq
    have h11 : q₁.1 = hdl W (T.tidN.nm (I.val v γ)) (Q.at γ) := by
      have := hj₀.1
      rw [ho1, hh1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hh2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_left hqD
    show V5f8fd950.SC.SafePTCl Post D _ q _ _
    unfold V5f8fd950.SC.SafePTCl
    refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_joinRev hs hj1
      (fun _ => by rw [Q.lvl_at γ]; exact hb) fun pq hpq p' hp' => ?_)
    have hmem : ((p', Obs.obs m₀ O₀) : LPart 𝔸 W T.Fml) ∈
        (((Designated.Ref.obsA T Γ m₀ O₀).star Q.assn).star F).sat γ := by
      refine ⟨(pq, Obs.obs m₀ O₀), f, ⟨(emp, Obs.obs m₀ O₀), (pq, Obs.none), ⟨rfl, rfl⟩,
        ⟨hpq, rfl⟩, join_obs pq _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ O₀) f.2 (Obs.obs m₀ O₀)
      rw [hf2]
      exact Obs.join_none_right _
    have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr (p', Obs.obs m₀ O₀) hmem (D ∪ supp pq)
      (hD.trans Finset.subset_union_left)
      (by show supp (𝔸 := 𝔸) p' ⊆ _; rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
      m₀ O₀
      (Obs.allows_self _ _)
    rw [hq2]
    exact this

theorem proof_scTotCl_detach : (scTotCl T).Detach :=
  fun {Γ l Post Q F v γ c} he hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  have hj1 : Join f.1 (hdl W (T.tidN.nm (I.val v γ)) (Q.at γ)) q.1 := by
    have := hj.1
    rw [hq₁] at this
    exact join_comm this
  show V5f8fd950.SC.SafePTCl Post D _ q _ _
  unfold V5f8fd950.SC.SafePTCl
  refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_detachRev hs hj1 he ?_)
  have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr f hf D hD hfD m O (hq2 ▸ ha)
  rw [hq2]
  exact this

theorem proof_scTotCl_newlock {tot : Prop} (ht : tot) : (scTotCl T).Newlock tot :=
  fun {Γ l Post R F γ d} hR hH hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
  change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
  change q ∈ _ at hq
  have hne : ((R.assn.star F).sat γ).Nonempty := ⟨q, hq⟩
  obtain ⟨q₁, f, ⟨hq₁, hn₁⟩, hf, hj⟩ := hq
  rw [psupp hW1 hj.1] at hqD
  have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
  have hq2 : q.2 = f.2 := by
    have := hj.2
    rw [hn₁] at this
    exact join_func this (Obs.join_none_left f.2)
  show V5f8fd950.SC.SafePTCl Post D _ q _ _
  unfold V5f8fd950.SC.SafePTCl
  refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_newlockRev hs (hR hne) hq₁ hj.1
    (fun _ => hH ht hne _ hq₁) fun ℓ hl p' hp' => ?_)
  have hsub : supp (𝔸 := 𝔸) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) ⊆ insert ℓ D := by
    refine (Finset.subset_of_eq (supp_cons (A := .base T.lck) γ (T.lckN.of ℓ))).trans ?_
    refine Finset.union_subset (hD.trans (Finset.subset_insert ℓ D)) ((T.lckN.supp_of ℓ).trans ?_)
    exact Finset.singleton_subset_iff.2 (Finset.mem_insert_self ℓ D)
  have hp'D : supp (𝔸 := 𝔸) p' ⊆ insert ℓ D := by
    rw [psupp hW1 hp', supp_cell]
    exact Finset.union_subset (hfD.trans (Finset.subset_insert ℓ D))
      (Finset.insert_subset_insert ℓ ((R.supp_at γ).trans hD))
  have hc : ((cell W ℓ (LCell.full false (R.at γ)), Obs.none) : LPart 𝔸 W T.Fml) ∈
      (lockA 1 one_pos (le_refl 1) (.var .z) R.wk).sat
        ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ)) := by
    refine ⟨?_, rfl, hR hne⟩
    show cell W ℓ (LCell.full false (R.at γ)) =
      cell W (T.lckN.nm (I.val (.var .z) ((γ, T.lckN.of ℓ) : I.env (.base T.lck :: Γ))))
        ⟨1, false, R.at γ, one_pos, le_refl 1⟩
    rw [Designated.Ref.val_var_z, T.lckN.nm_of]
    rfl
  have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr ℓ (p', f.2)
    ⟨(cell W ℓ (LCell.full false (R.at γ)), Obs.none), f, hc, hf, join_none (join_comm hp') f.2⟩
    (insert ℓ D) hsub hp'D m O (hq2 ▸ ha)
  rw [hq2]
  exact this

theorem proof_scTotCl_acquire {tot : Prop} (ht : tot) : (scTotCl T).Acquire tot :=
  fun {Γ l Post R F v m₀ O₀ x hx hx' γ c} hb hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨qo, qc, ⟨ho1, ho2⟩, ⟨hc1, hc2, hc3⟩, hj₀⟩, hf, hj⟩ := hq
    have h11 : q₁.1 = cellAt x hx hx' false v R γ := by
      have := hj₀.1
      rw [ho1, hc1] at this
      exact join_func this (join_comm (join_emp _))
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) ⟨x, false, R.at γ, hx, hx'⟩) q.1 := by
      have := hj.1
      rw [h11] at this
      exact join_comm this
    rw [psupp hW1 hj1] at hqD
    show V5f8fd950.SC.SafePTCl Post D _ q _ _
    unfold V5f8fd950.SC.SafePTCl
    refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_acquireRev hs
      (cl := ⟨x, false, R.at γ, hx, hx'⟩) rfl hj1 (fun _ => ?_) fun pR hpR p₁ p' h1 h2 => ?_)
    · show Below (T.lvl (R.at γ)) m₀ O₀
      rw [R.lvl_at γ]
      exact hb ht
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D ∪ supp pR := by
      rw [psupp hW1 h2, psupp hW1 h1, Designated.Ref.supp_cell_setHeld]
      exact Finset.union_subset_union_left hqD
    obtain ⟨bc, h3, h4⟩ := join_assoc h1 h2
    have hmem : ((p', Obs.obs m₀ (insert R.lv O₀)) : LPart 𝔸 W T.Fml) ∈
        ((((Designated.Ref.obsA T Γ m₀ (insert R.lv O₀)).star R.assn).star (heldA x hx hx' v R)).star F).sat
          γ := by
      refine ⟨(bc, Obs.obs m₀ (insert R.lv O₀)), f, ⟨(pR, Obs.obs m₀ (insert R.lv O₀)),
        (cellAt x hx hx' true v R γ, Obs.none), ⟨(emp, Obs.obs m₀ (insert R.lv O₀)),
          (pR, Obs.none), ⟨rfl, rfl⟩, ⟨hpR, rfl⟩, join_obs pR _⟩, ⟨rfl, rfl, hc3⟩, ?_⟩, hf, ?_⟩
      · exact ⟨join_comm h3, Obs.join_none_right _⟩
      · refine ⟨join_comm h4, ?_⟩
        show Join (Obs.obs m₀ (insert R.lv O₀)) f.2 (Obs.obs m₀ (insert R.lv O₀))
        rw [hf2]
        exact Obs.join_none_right _
    have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr (p', Obs.obs m₀ (insert R.lv O₀)) hmem
      (D ∪ supp pR) (hD.trans Finset.subset_union_left) hp'D m₀ (insert R.lv O₀)
      (Obs.allows_self _ _)
    show V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl _ _ (D ∪ supp pR) c p' m₀
      (insert (T.lvl (R.at γ)) O₀)
    rw [R.lvl_at γ, hq2]
    exact V5f8fd950.SC.Pool.TotCl.conseq this (fun O'' _ => postPT_obs Post m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem proof_scTotCl_release {tot : Prop} (ht : tot) : (scTotCl T).Release tot :=
  fun {Γ l Post R F v m₀ O₀ x hx hx' γ c} hH hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨q₂, qc, ⟨qo, qR, ⟨ho1, ho2⟩, ⟨hR1, hR2⟩, hj₀⟩, ⟨hc1, hc2, hc3⟩, hj₁⟩, hf, hj⟩ :=
      hq
    have h21 : q₂.1 = qR.1 := by
      have := hj₀.1
      rw [ho1] at this
      exact join_func this (join_comm (join_emp _))
    have h22 : q₂.2 = Obs.obs m₀ O₀ := by
      have := hj₀.2
      rw [ho2, hR2] at this
      exact join_func this (Obs.join_none_right _)
    have h12 : q₁.2 = Obs.obs m₀ O₀ := by
      have := hj₁.2
      rw [h22, hc2] at this
      exact join_func this (Obs.join_none_right _)
    have hf2 : f.2 = Obs.none := by
      have := hj.2
      rw [h12] at this
      rcases Obs.join_iff.1 this with ⟨h, -⟩ | ⟨h, -⟩
      · exact (Obs.noConfusion h)
      · exact h
    have hq2 : q.2 = Obs.obs m₀ O₀ := by
      have := hj.2
      rw [h12, hf2] at this
      exact join_func this (Obs.join_none_right _)
    rw [hq2] at ha
    obtain ⟨rfl, rfl⟩ := Obs.allows_obs.1 ha
    have hjR : Join qR.1 (cellAt x hx hx' true v R γ) q₁.1 := by
      have := hj₁.1
      rwa [h21, hc1] at this
    obtain ⟨p₀, h5, h6⟩ : ∃ p₀, Join qR.1 f.1 p₀ ∧
        Join p₀ (cellAt x hx hx' true v R γ) q.1 := by
      obtain ⟨cf, h1, h2⟩ := join_assoc hjR hj.1
      obtain ⟨p₀, h3, h4⟩ := join_assoc' h2 (join_comm h1)
      exact ⟨p₀, h3, h4⟩
    show V5f8fd950.SC.SafePTCl Post D _ q _ _
    unfold V5f8fd950.SC.SafePTCl
    refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_releaseRev hs
      (cl := ⟨x, true, R.at γ, hx, hx'⟩) rfl hc3 h6 hR1 h5
      (fun _ => hH ht _ hR1) fun p' hp' => ?_)
    have hp'D : supp (𝔸 := 𝔸) p' ⊆ D := by
      have e1 : supp (𝔸 := 𝔸) q.1 = supp p₀ ∪ supp (cell W (T.lckN.nm (I.val v γ))
          (⟨x, true, R.at γ, hx, hx'⟩ : LCell T.Fml)) := psupp hW1 h6
      rw [e1, psupp hW1 h5] at hqD
      rw [psupp hW1 hp', Designated.Ref.supp_cell_setHeld]
      exact Finset.union_subset
        ((Finset.subset_union_right.trans Finset.subset_union_left).trans hqD)
        (Finset.subset_union_right.trans hqD)
    have hmem : ((p', Obs.obs m₀ (O₀.erase R.lv)) : LPart 𝔸 W T.Fml) ∈
        (((Designated.Ref.obsA T Γ m₀ (O₀.erase R.lv)).star (lockA x hx hx' v R)).star F).sat γ := by
      refine ⟨(cellAt x hx hx' false v R γ, Obs.obs m₀ (O₀.erase R.lv)), f,
        ⟨(emp, Obs.obs m₀ (O₀.erase R.lv)), (cellAt x hx hx' false v R γ, Obs.none), ⟨rfl, rfl⟩,
          ⟨rfl, rfl, hc3⟩, join_obs _ _⟩, hf, join_comm hp', ?_⟩
      show Join (Obs.obs m₀ (O₀.erase R.lv)) f.2 (Obs.obs m₀ (O₀.erase R.lv))
      rw [hf2]
      exact Obs.join_none_right _
    have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr (p', Obs.obs m₀ (O₀.erase R.lv)) hmem D hD hp'D m₀
      (O₀.erase R.lv)
      (Obs.allows_self _ _)
    show V5f8fd950.SC.Pool.TotCl I.Mt T.sem T.lvl _ _ D c p' m₀ (O₀.erase (T.lvl (R.at γ)))
    rw [R.lvl_at γ, hq2]
    exact V5f8fd950.SC.Pool.TotCl.conseq this (fun O'' _ => postPT_obs Post m₀ _ _ _ _ O'')
      fun _ _ => subset_rfl

theorem proof_scTotCl_destroy : (scTotCl T).Destroy :=
  fun {Γ l Post R F v γ c} hr (q : LPart 𝔸 W T.Fml) hq D hD hs hqD m O ha => by
    change supp (𝔸 := 𝔸) q.1 ⊆ D at hqD
    change q ∈ _ at hq
    obtain ⟨q₁, f, ⟨hq₁, hn₁, -⟩, hf, hj⟩ := hq
    rw [psupp hW1 hj.1] at hqD
    have hfD : supp (𝔸 := 𝔸) f.1 ⊆ D := Finset.union_subset_right hqD
    have hq2 : q.2 = f.2 := by
      have := hj.2
      rw [hn₁] at this
      exact join_func this (Obs.join_none_left f.2)
    have hj1 : Join f.1 (cell W (T.lckN.nm (I.val v γ)) (LCell.full false (R.at γ))) q.1 := by
      have := hj.1
      rw [hq₁] at this
      exact join_comm this
    show V5f8fd950.SC.SafePTCl Post D _ q _ _
    unfold V5f8fd950.SC.SafePTCl
    refine proof_totCl_foldP hE hI hW1 hL (Machine.safeDTF_destroyRev hs hj1 fun pR hpR p' hp' => ?_)
    have this : V5f8fd950.SC.SafePTCl Post _ _ _ _ _ := hr (p', f.2)
      ⟨(pR, Obs.none), f, ⟨hpR, rfl⟩, hf, join_none (join_comm hp') f.2⟩
      (D ∪ supp pR) (hD.trans Finset.subset_union_left)
      (by show supp (𝔸 := 𝔸) p' ⊆ _; rw [psupp hW1 hp']; exact Finset.union_subset_union_left hfD)
      m O (hq2 ▸ ha)
    rw [hq2]
    exact this

end Model

end SSA.V5f8fd950.Ref
