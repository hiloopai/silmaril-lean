module

public import Silmaril.SSA.Krishnaswami.Conc.ValidTot.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/ValidTot.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

theorem proof_postT_wk {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (O O' : Finset ℕ) : postT (L.wk (A := A)) γ o O O' = postT L γ.1 o O O' := by
  ext y
  show (_ ∈ (L.wk (A := A)).at γ y.1 ∧ _) ↔ _
  simp only [LTyR.at_wk]
  rfl

theorem proof_postT_set_subset {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs)
    {O O' : Finset ℕ} (h : o = Obs.none → O' = O) (O'' : Finset ℕ) :
    postT L γ (o.set O') O' O'' ⊆ postT L γ o O O'' := fun y hy => by
  obtain ⟨h1, h2⟩ := hy
  rw [Obs.set_set] at h1
  exact ⟨h1, fun ho => (h2 (Obs.set_eq_none.2 ho)).trans (h ho)⟩

theorem proof_supports_postT {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs)
    (O O' : Finset ℕ) : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (postT L γ o O O') :=
  supports_set fun π hπ y ⟨hy, h2⟩ => ⟨by
    have := LTyR.at_smul_mem π L γ y.1 _ hy
    rwa [smul_eq_of_fixes_supp hπ] at this, h2⟩

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem SafeAtT.proof_names (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (h : SafeAtT L γ D c q m O) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D) :
    I.Mt.SafeDTot True T.sem T.lvl (Machine.namesPostT (postT L γ q.2 O)) (fun _ _ => ∅) D c q.1
      m O :=
  Machine.SafeDTot.conseq
    (Machine.SafeDTot.names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
      (S₀ := fun _ => ∅) (fun O' => supports_mono hD (proof_supports_postT L γ q.2 O O'))
      (fun _ => supports_emptyParts _) h.supports hq h)
    (fun _ _ => subset_rfl) fun _ _ _ hy => hy.1

theorem SafeAtT.proof_bind (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D)
    (hq : supp q.1 ⊆ D) (ha : q.2.Allows m O) (hc : SafeAtT M γ D c q m O)
    (hk : ∀ (x : I.lab k), ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸, supp γ ∪ supp x ⊆ D' →
      supp q'.1 ⊆ D' → ∀ O' : Finset ℕ, q'.2.Allows m O' → SafeAtT L γ D' (d x) q' m O') :
    SafeAtT L γ D (Tree.bind c d) q m O := by
  refine Machine.SafeDTot.bind hd hD (hc.proof_names hE hW1 hD hq) fun O' D' x p' hDD hx hm => ?_
  obtain ⟨⟨hO, hnone⟩, hp'⟩ := hm
  have := hk x (p', q.2.set O') hO D'
    (Finset.union_subset (hD.trans hDD) (supp_of_supports_ret hx)) hp' O' (ha.set O')
  exact Machine.SafeDTot.conseq this (fun O'' _ => proof_postT_set_subset L γ q.2 hnone O'')
    fun _ _ => subset_rfl

theorem SafeAtT.proof_frame {γ : I.env Γ} {D : Finset 𝔸} {c : T.Tr (I.lab l)}
    {q f qf : LPart 𝔸 W T.Fml} {m : WithTop ℕ} {O : Finset ℕ} (h : SafeAtT L γ D c q m O)
    {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) (ha : qf.2.Allows m O) :
    SafeAtT (L.star F) γ D c qf m O := by
  refine Machine.SafeDTot.conseq (Machine.SafeDTot.frame h (f := f.1) (pf := qf.1) hj.1)
    (fun O' _ y hy => ?_) (fun _ _ y hy => ?_)
  · obtain ⟨p, hp, hO, hnone⟩ := hy
    show _ ∈ (L.star F).at γ y.1 ∧ _
    simp only [LTyR.at_star]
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
  · obtain ⟨p, -, hp⟩ := hy
    exact hp

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem CValidLabT.proof_stoup (L : LTyR T.parts Γ l) : CValidLabT L .stoup L :=
  fun γ e q hq D hD _ m O ha => by
    refine Machine.safeDTot_ret (supports_ret_of (Finset.subset_union_right.trans hD))
      ⟨?_, fun _ => rfl⟩
    show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ e
    rw [ha.set_self]
    exact hq

theorem CValidLabT.proof_pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CValidLabT L t M₁)
    (hs : CValidLabT L s M₂) : CValidLabT L (.pair t s) (.prod M₁ M₂) :=
  fun γ e q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht γ e q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs γ e q hq D (by rw [← e1]; exact hD) hqD

theorem CValidLabT.proof_lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} (φ : Fx)
    (h : CValidRegT L.wk r P) : CValidLabT L (.lam r) (.arr A P φ) :=
  fun γ a q hq D hD hqD m O ha => by
    have := h (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD m O ha
    unfold SafeAtT at this ⊢
    simp only [proof_postT_wk] at this
    exact this

theorem CValidLabT.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k}
    {t : CTm T Γ l (.lab k)} (h : CValidLabT L t M) (F : CAssn T Γ) :
    CValidLabT (L.star F) t (M.star F) := fun γ e q hq D hD hqD m O ha => by
  rw [LTyR.at_star] at hq
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact (h γ e q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD) m O (ha.left hj.2)).proof_frame hf hj
    ha

theorem CValidLabT.proof_slet (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {M : LTyR T.parts Γ k} {K : LTyR T.parts Γ k'} {t : CTm T Γ l (.lab k)}
    {s : CTm T Γ k (.lab k')} (ht : CValidLabT L t M) (hs : CValidLabT M s K) :
    CValidLabT L (.slet t s) K := fun γ e q hq D hD hqD m O ha =>
  SafeAtT.proof_bind hE hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD ha
    (hs γ e q hq D hD hqD m O ha) fun x q' hq' D' hD' hqD' O' ha' =>
      ht γ x q' hq' D' hD' hqD' m O' ha'

theorem CValidLabT.proof_fix (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty}
    {K : LTyR T.parts Γ k} {M : LTyR T.parts (O :: Γ) k'} {s : CTm T Γ l (.lab k)}
    {t : CTm T Γ (.prod k k') (.lab k')} (ρ : T.parts.ty O → T.parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) (hwf : WellFounded ρ)
    (hs : CValidLabT L s K) (ht : CValidLabT (.prod K.wk (M.lower ρ hρ)) t.wk M) :
    CValidLabT L (.fix s t) M.ex := fun γ e q hq D hD hqD m O₀ ha => by
  rw [LTyR.at_ex] at hq
  obtain ⟨n₀, hq⟩ := hq
  have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
  have hE' := Model.mt_equivariant (I := I) hE
  -- the invariant at a variant
  let J : T.parts.ty O → PostT 𝔸 W T.Fml (I.lab k') := fun n O' D' =>
    {y | (∃ π : FinPerm 𝔸, ((y.2, q.2.set O') : LPart 𝔸 W T.Fml) ∈ M.at (γ, π • n) y.1) ∧
      (q.2 = Obs.none → O' = O₀) ∧ supp y.2 ⊆ D'}
  -- the loop, for the postcondition of `K` with the names of the part known
  have hloop : I.Mt.SafeDTot True T.sem T.lvl (Machine.namesPostT (postT K γ q.2 O₀))
      (fun _ _ => ∅) D (Tree.dagger (t.den γ) e) q.1 m O₀ := by
    have hJ₀ : (e, q.1) ∈ J n₀ O₀ D := by
      refine ⟨⟨1, ?_⟩, fun _ => rfl, hqD⟩
      show ((q.1, q.2.set O₀) : LPart 𝔸 W T.Fml) ∈ M.at (γ, (1 : FinPerm 𝔸) • n₀) e
      rw [one_smul, ha.set_self]
      exact hq
    refine Machine.SafeDTot.dagger (r := ρ) hwf (c := t.den γ) (sc := supp γ)
      (t.funSupports_den γ) (Q := Machine.namesPostT (postT K γ q.2 O₀)) (J := J)
      (Sp := fun _ _ => ∅) (m := m) ?_ (n := n₀) (D := D) (x := e) (p := q.1) (O := O₀) hsub
      (supports_ret_of (Finset.subset_union_right.trans hD)) hJ₀
    intro n O' D' x p hsc hx hm
    obtain ⟨⟨π, hπ⟩, hnone, hp⟩ := hm
    have hxD : supp x ⊆ D' := supp_of_supports_ret hx
    -- the body at the variant, knowing its names
    have e0 : supp (𝔸 := 𝔸) ((γ, π • n) : I.env (O :: Γ)) = supp γ ∪ supp (π • n) :=
      supp_cons (A := O) γ (π • n)
    have hsup : supp (𝔸 := 𝔸) ((γ, π • n) : I.env (O :: Γ)) ∪ supp x ⊆ D' ∪ supp (π • n) := by
      rw [e0]
      exact Finset.union_subset (Finset.union_subset_union_left hsc)
        (hxD.trans Finset.subset_union_left)
    have h1 := ht (γ, π • n) x (p, q.2.set O') hπ (D' ∪ supp (π • n)) hsup
      (hp.trans Finset.subset_union_left) m O' (ha.set O')
    unfold SafeAtT at h1
    rw [CTm.den_wk] at h1
    -- its postcondition, which does not have the names of the variant
    let Q₀ : Finset ℕ → Set ((I.lab k ⊕ I.lab k') × Part 𝔸 W T.Fml) := fun O'' =>
      sumPost (postT K γ q.2 O₀ O'')
        {y | (∃ n', ρ n' n ∧ ∃ π' : FinPerm 𝔸,
          ((y.2, q.2.set O'') : LPart 𝔸 W T.Fml) ∈ M.at (γ, π' • n') y.1) ∧
          (q.2 = Obs.none → O'' = O₀)}
    have h2 : I.Mt.SafeDTot True T.sem T.lvl (fun O'' _ => Q₀ O'') (fun _ _ => ∅)
        (D' ∪ supp (π • n)) (t.den γ x) p m O' := by
      refine Machine.SafeDTot.conseq h1 (fun O'' _ y hy => ?_) fun _ _ => subset_rfl
      obtain ⟨hy1, hy2⟩ := hy
      rw [Obs.set_set] at hy1
      have hn' : q.2 = Obs.none → O'' = O₀ := fun ho =>
        (hy2 (Obs.set_eq_none.2 ho)).trans (hnone ho)
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a =>
        refine ⟨?_, hn'⟩
        have : ((p', q.2.set O'') : LPart 𝔸 W T.Fml) ∈ (K.wk (A := O)).at (γ, π • n) a := hy1
        rwa [LTyR.at_wk] at this
      | inr b =>
        have : ((p', q.2.set O'') : LPart 𝔸 W T.Fml) ∈ (M.lower ρ hρ).at (γ, π • n) b := hy1
        rw [LTyR.at_lower] at this
        obtain ⟨m', hm', hw⟩ := this
        refine ⟨⟨π⁻¹ • m', ?_, π, ?_⟩, hn'⟩
        · have := hρ π⁻¹ _ _ hm'
          rwa [inv_smul_smul] at this
        · rw [smul_inv_smul]
          exact hw
    have hQ₀ : ∀ O'', Supports (↑D' : Set 𝔸) (Q₀ O'') := fun O'' =>
      supports_set fun σ hσ y hy => by
        have hσγ : σ • γ = γ := smul_eq_of_fixes_supp fun a ha => hσ a (hsc ha)
        obtain ⟨z, p'⟩ := y
        cases z with
        | inl a =>
          exact Supports.smul_mem (proof_supports_postT K γ q.2 O₀ O'') (fun a ha => hσ a (hsc ha))
            (p := (a, p')) hy
        | inr b =>
          obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy
          refine ⟨⟨n', hn', σ * π', ?_⟩, hno⟩
          have := LTyR.at_smul_mem σ M (γ, π' • n') b _ hw
          rw [mul_smul]
          have e1 : σ • ((γ, π' • n') : I.env (O :: Γ)) = (γ, σ • π' • n') :=
            Prod.ext hσγ rfl
          rwa [e1] at this
    have h3 := Machine.SafeDTot.forget_names hE' hW1 T.sem_smul T.lvl_smul (S₀ := fun _ => ∅)
      hQ₀ (fun _ => supports_emptyParts _)
      (supports_mono (Finset.union_subset hsc hxD) ((t.funSupports_den γ).apply x)) hp h2
    refine Machine.SafeDTot.conseq h3 (fun O'' D'' y hy => ?_) fun _ _ _ hy => hy.1
    obtain ⟨hy1, hy2⟩ := hy
    obtain ⟨z, p'⟩ := y
    cases z with
    | inl a => exact ⟨hy1, hy2⟩
    | inr b =>
      obtain ⟨⟨n', hn', π', hw⟩, hno⟩ := hy1
      exact ⟨n', hn', ⟨π', hw⟩, hno, hy2⟩
  -- then the label term `s`
  refine Machine.SafeDTot.bind (s.funSupports_den γ) hsub hloop fun O' D' x p' hDD hx hm => ?_
  obtain ⟨⟨hO, hnone⟩, hp'⟩ := hm
  have := hs γ x (p', q.2.set O') hO D'
    (Finset.union_subset (hsub.trans hDD) (supp_of_supports_ret hx)) hp' m O' (ha.set O')
  exact Machine.SafeDTot.conseq this (fun O'' _ => proof_postT_set_subset L γ q.2 hnone O'')
    fun _ _ => subset_rfl

theorem CValidLabT.proof_ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {t : CTm T Γ l (.lab k)} {M : LTyR T.parts (A :: Γ) k}
    (h : CValidLabT L.wk t.wk M) : CValidLabT L t M.ex := fun γ e q hq D hD hqD m O ha => by
  rw [LTyR.at_ex] at hq
  obtain ⟨a, hq⟩ := hq
  have h1 := h (γ, a) e q hq (D ∪ supp a)
    (by
      rw [supp_cons]
      intro b hb
      have := @hD b
      simp only [Finset.mem_union] at hb this ⊢
      tauto)
    (hqD.trans Finset.subset_union_left) m O ha
  unfold SafeAtT at h1 ⊢
  rw [CTm.den_wk] at h1
  simp only [proof_postT_wk] at h1
  exact Machine.SafeDTot.conseq
    (Machine.SafeDTot.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
      (S₀ := fun _ => ∅)
      (fun O' => supports_mono (Finset.subset_union_left.trans hD) (proof_supports_postT L γ q.2 O O'))
      (fun _ => supports_emptyParts _) (supports_mono hD ((t.funSupports_den γ).apply e)) hqD h1)
    (fun _ _ _ hy => hy.1) fun _ _ _ hy => hy.1

theorem CValidRegT.proof_app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CValidLabT L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CValidRegT L (.app t v) (P.subst v) := fun γ q hq D hD hqD => by
  have hq' : q ∈ P.sat (γ, T.parts.val v γ) := hq
  rw [T.val_eq] at hq'
  exact h γ (I.val v γ) q hq' D (Finset.union_subset hD ((supp_val v γ).trans hD)) hqD

theorem CValidRegT.proof_let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A}
    {r : CTm T (A :: Γ) l .reg} (h : CValidRegT L.wk r (P.wk.and (Assn.eqTop v))) :
    CValidRegT L (.let_ v r) P := fun γ q hq D hD hqD m O ha => by
  have := h (γ, I.val v γ) q ⟨hq, (T.val_eq v γ).symm⟩ D (by rw [supp_cons_val]; exact hD) hqD
    m O ha
  unfold SafeAtT at this ⊢
  simp only [proof_postT_wk] at this
  exact this

theorem CValidRegT.proof_letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CValidRegT L.wk.wk r (P.wk.wk.and (Assn.pairTop v))) :
    CValidRegT L (.letpair v r) P := fun γ q hq D hD hqD m O ha => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v γ).1 ∪ supp (I.val v γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v γ).1) : I.env (A :: Γ))
        (I.val v γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v γ).1 ∪ supp (I.val v γ).2 = supp (I.val v γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v γ)
  have := h ((γ, (I.val v γ).1), (I.val v γ).2) q ⟨hq, T.val_eq v γ⟩ D (by rw [e1]; exact hD) hqD
    m O ha
  unfold SafeAtT at this ⊢
  simp only [proof_postT_wk] at this
  exact this

theorem CValidRegT.proof_case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CValidRegT L.wk r₁ (P.wk.and (Assn.inlTop v)))
    (h₂ : CValidRegT L.wk r₂ (P.wk.and (Assn.inrTop v))) :
    CValidRegT L (.case v r₁ r₂) P := fun γ q hq D hD hqD m O ha => by
  have hs := supp_val v γ
  unfold SafeAtT
  simp only [CTm.den]
  cases hv : I.val v γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD m O ha
    unfold SafeAtT at this
    simp only [proof_postT_wk] at this
    exact this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD m O ha
    unfold SafeAtT at this
    simp only [proof_postT_wk] at this
    exact this

theorem CValidRegT.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) {P : CAssn T Γ} {r : CTm T Γ l .reg}
    (h : CValidRegT L r P) (F : CAssn T Γ) : CValidRegT (L.star F) r (P.star F) :=
  fun γ q hq D hD hqD m O ha => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h γ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD) m O (ha.left hj.2)).proof_frame hf hj
      ha

theorem CValidRegT.proof_ex (hE : I.mach.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    {r : CTm T Γ l .reg} {P : CAssn T (A :: Γ)} (h : CValidRegT L.wk r.wk P) :
    CValidRegT L r P.ex := fun γ q hq D hD hqD m O ha => by
  obtain ⟨a, hq⟩ := hq
  have h1 := h (γ, a) q hq (D ∪ supp a)
    (by rw [supp_cons]; exact Finset.union_subset_union_left hD)
    (hqD.trans Finset.subset_union_left) m O ha
  unfold SafeAtT at h1 ⊢
  rw [CTm.den_wk] at h1
  simp only [proof_postT_wk] at h1
  exact Machine.SafeDTot.conseq
    (Machine.SafeDTot.forget_names (Model.mt_equivariant hE) hW1 T.sem_smul T.lvl_smul
      (S₀ := fun _ => ∅) (fun O' => supports_mono hD (proof_supports_postT L γ q.2 O O'))
      (fun _ => supports_emptyParts _) (supports_mono hD (r.supports_den γ)) hqD h1)
    (fun _ _ _ hy => hy.1) fun _ _ _ hy => hy.1

end Rules

end Ref

end SSA
