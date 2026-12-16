module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.EffValid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/EffValid.lean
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
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ}

theorem proof_postE_set {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env Γ) (o : Obs) (O : Finset ℕ)
    (π : Pred) (hO : π = .ro → o.set O = o) : postE L γ (o.set O) π = postE L γ o π := by
  by_cases hπ : π = .ro
  · rw [hO hπ]
  · ext y
    show (∃ O', _ ∧ (π = .ro → _)) ∧ _ ↔ (∃ O', _ ∧ (π = .ro → _)) ∧ _
    simp only [Obs.set_set, hπ, false_imp_iff]

theorem proof_postE_wk {A : S.Ty} {l : S.LTy} (L : LTyR T.parts Γ l) (γ : I.env (A :: Γ)) (o : Obs)
    (π : Pred) : postE (L.wk (A := A)) γ o π = postE L γ.1 o π := by
  ext y
  show (∃ O', _ ∈ (L.wk (A := A)).at γ y.1 ∧ _) ∧ _ ↔ (∃ O', _ ∧ _) ∧ _
  simp only [LTyR.at_wk, LTyR.fx_wk]

variable (Es : EffSem I)

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l} {π : Pred}

theorem _root_.SSA.Designated.SC.EffAt.proof_names (hW1 : NomSepAlg.W1 𝔸 W) {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab l)}
    {q : LPart 𝔸 W T.Fml} (h : EffAt Es π L γ D c q) (hq : supp q.1 ⊆ D) :
    I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
      (fun D => {y | y ∈ postE L γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D c q.1 :=
  Machine.PiSafeRev.conseq (Machine.PiSafeRev.names hW1 hq h) (fun _ => subset_rfl) fun _ _ hy => hy.1

theorem _root_.SSA.Designated.SC.EffAt.proof_bind (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {γ : I.env Γ}
    {D : Finset 𝔸}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAt Es π M γ D c q)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAt Es π L γ D' (d x) q') :
    EffAt Es π L γ D (Tree.bind c d) q := by
  refine Machine.PiSafeRev.bind (Es.laws π) hd hD (hc.proof_names hW1 hq) fun D' x p' hDD hx hm => ?_
  obtain ⟨⟨⟨O, hO, hro⟩, hπ⟩, hp'⟩ := hm
  have := hk x hπ (p', q.2.set O) hO D'
    (Finset.union_subset (hD.trans hDD) (supp_of_supports_ret hx)) hp'
  unfold SC.EffAt at this
  rwa [proof_postE_set _ _ _ _ _ hro] at this

theorem _root_.SSA.Designated.SC.EffAt.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : EffAt Es π L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    EffAt Es π (L.star F) γ D c qf := by
  refine Machine.PiSafeRev.conseq
    (Machine.PiSafeRev.frame (Es.laws π) hW1 (Model.mt_persAct hLoc hW1) (thrGen_frame π) h
      (f := f.1) (pf := qf.1) hj.1)
    (fun _ y hy => ?_) (fun _ y hy => ?_)
  · obtain ⟨p, hp, ⟨O, hO, hro⟩, hπ⟩ := hy
    refine ⟨?_, by rw [LTyR.fx_star]; exact hπ⟩
    rcases Obs.join_iff.1 hj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨O', hO'⟩ := f.2.exists_set
      refine ⟨O', ?_, fun _ => by rw [h2, hO']⟩
      rw [LTyR.at_star]
      refine ⟨(p, q.2.set O), f, hO, hf, hp, ?_⟩
      show Join (q.2.set O) f.2 (qf.2.set O')
      rw [h1, h2, hO']
      exact Obs.join_none_left _
    · refine ⟨O, ?_, fun hr => by rw [h2]; exact hro hr⟩
      rw [LTyR.at_star]
      refine ⟨(p, q.2.set O), f, hO, hf, hp, ?_⟩
      show Join (q.2.set O) f.2 (qf.2.set O)
      rw [h1, h2]
      exact Obs.join_none_right _
  · obtain ⟨p, -, hp⟩ := hy
    exact hp

end Laws

section Rules

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l}

theorem _root_.SSA.Designated.SC.CEffLab.proof_stoup (L : LTyR T.parts Γ l) : CEffLab (ξ := ξ) Es L .stoup L :=
  fun π γ e hπ q hq D hD _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.piSafe_retRev (supports_ret_of (Finset.subset_union_right.trans hD))
      ((Es.laws π).ret _ _ _) ⟨⟨O, ?_, fun _ => hO⟩, hπ⟩
    show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ e
    rw [hO]
    exact hq

theorem _root_.SSA.Designated.SC.CEffLab.proof_pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ ξ l (.lab k)} {s : CTm T Γ ξ l (.lab k')} (ht : CEffLab Es L t M₁)
    (hs : CEffLab Es L s M₂) : CEffLab Es L (.pair t s) (.prod M₁ M₂) :=
  fun π γ e hπ q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht π γ e hπ q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs π γ e hπ q hq D (by rw [← e1]; exact hD) hqD

theorem _root_.SSA.Designated.SC.CEffLab.proof_lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) ξ.c l .reg}
    {φ : Fx}
    (h : CEffReg Es L.wk r P φ) : CEffLab Es L (.lam r) (.arr A P φ) :=
  fun π γ a hπ q hq D hD hqD => by
    have := h π hπ (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD
    unfold SC.EffAt at this ⊢
    rwa [proof_postE_wk] at this

theorem _root_.SSA.Designated.SC.CEffLab.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyR T.parts Γ k} {t : CTm T Γ ξ l (.lab k)} (h : CEffLab Es L t M) (F : CAssn T Γ) :
    CEffLab Es (L.star F) t (M.star F) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.at_star] at hq
  rw [LTyR.fx_star] at hπ
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact (h π γ e hπ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).proof_frame hW1 hLoc hf hj

theorem _root_.SSA.Designated.SC.CEffLab.proof_fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyR T.parts Γ k}
    {M : LTyR T.parts Γ k'}
    {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k k') (.lab k')} (hs : CEffLab Es L s K)
    (ht : CEffLab Es (.prod K M) t M) : CEffLab Es L (.fix s t) M :=
  fun π γ e hπ q hq D hD hqD => by
    have hsub : supp γ ⊆ D := Finset.subset_union_left.trans hD
    obtain ⟨O₀, hO₀⟩ := q.2.exists_set
    -- the loop, for the postcondition of `K` with the names of the part known
    have hloop : I.Mt.PiSafeRev T.sem (Es.Ψ π) (thrGen π)
        (fun D => {y | y ∈ postE K γ q.2 π ∧ supp y.2 ⊆ D}) (fun _ => ∅) D
        (Tree.dagger (t.den γ) e) q.1 := by
      refine Machine.PiSafeRev.dagger (Es.laws π) (t.funSupports_den γ)
        (J := fun D => {y | y ∈ postE M γ q.2 π ∧ supp y.2 ⊆ D})
        (fun D' x p hsc hx hm => ?_) hsub
        (supports_ret_of (Finset.subset_union_right.trans hD))
        ⟨⟨⟨O₀, by rw [hO₀]; exact hq, fun _ => hO₀⟩, hπ⟩, hqD⟩
      obtain ⟨⟨⟨O, hO, hro⟩, hπx⟩, hp⟩ := hm
      have h1 := ht π γ x hπx (p, q.2.set O) hO D'
        (Finset.union_subset hsc (supp_of_supports_ret hx)) hp
      refine Machine.PiSafeRev.conseq (h1.proof_names hW1 hp) (fun D'' y hy => ?_) fun _ => subset_rfl
      obtain ⟨hy1, hy2⟩ := hy
      have hy1' : y ∈ postE (LTyR.prod K M) γ q.2 π := by
        rw [← proof_postE_set _ _ _ _ _ hro]
        exact hy1
      obtain ⟨⟨O', hO', hro'⟩, hπy⟩ := hy1'
      rw [LTyR.fx_prod] at hπy
      obtain ⟨z, p'⟩ := y
      cases z with
      | inl a => exact ⟨⟨⟨O', hO', hro'⟩, hπy⟩, hy2⟩
      | inr b => exact ⟨⟨⟨O', hO', hro'⟩, hπy⟩, hy2⟩
    -- then the label term `s`
    refine Machine.PiSafeRev.bind (Es.laws π) (s.funSupports_den γ) hsub hloop
      fun D' x p' hDD hx hm => ?_
    obtain ⟨⟨⟨O, hO, hro⟩, hπx⟩, hp'⟩ := hm
    have := hs π γ x hπx (p', q.2.set O) hO D'
      (Finset.union_subset (hsub.trans hDD) (supp_of_supports_ret hx)) hp'
    unfold SC.EffAt at this
    rwa [proof_postE_set _ _ _ _ _ hro] at this

theorem _root_.SSA.Designated.SC.CEffReg.proof_app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ ξ l (.lab (.arr A))} (h : CEffLab Es L t (.arr A P φ)) (v : Tm S .pure ξ.ctx A) :
    CEffReg Es L (.app t v) (P.subst v.lg) φ := fun π hπ γ q hq D hD hqD => by
  have hq' : q ∈ P.sat (γ, T.parts.val v.lg γ) := hq
  rw [T.val_eq] at hq'
  exact h π γ (I.val v.lg γ) hπ q hq' D (Finset.union_subset hD ((supp_val v.lg γ).trans hD)) hqD

theorem _root_.SSA.Designated.SC.CEffReg.proof_let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx A} {δ : Fx}
    {r : CTm T (A :: Γ) ξ.c l .reg} (h : CEffReg Es L.wk r (P.wk.and (Assn.eqTop v.lg)) δ) :
    CEffReg Es L (.let_ v r) P δ := fun π hπ γ q hq D hD hqD => by
  have := h π hπ (γ, I.val v.lg γ) q ⟨hq, (T.val_eq v.lg γ).symm⟩ D
    (by rw [supp_cons_val]; exact hD) hqD
  unfold SC.EffAt at this ⊢
  rwa [proof_postE_wk] at this

theorem _root_.SSA.Designated.SC.CEffReg.proof_letpair {A B : S.Ty} {P : CAssn T Γ}
    {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx}
    {r : CTm T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffReg Es L.wk.wk r (P.wk.wk.and (Assn.pairTop v.lg)) δ) :
    CEffReg Es L (.letpair v r) P δ := fun π hπ γ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
      supp γ := by
    have h0 : supp (𝔸 := 𝔸) (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ)) =
        supp γ ∪ supp (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 := by
      have := supp_cons (Γ := A :: Γ) (A := B) ((γ, (I.val v.lg γ).1) : I.env (A :: Γ))
        (I.val v.lg γ).2
      rw [supp_cons] at this
      exact this
    rw [h0, Finset.union_assoc]
    have h1 : supp (𝔸 := 𝔸) (I.val v.lg γ).1 ∪ supp (I.val v.lg γ).2 = supp (I.val v.lg γ) :=
      (supp_prod _ _).symm
    rw [h1]
    exact Finset.union_eq_left.2 (supp_val v.lg γ)
  have := h π hπ ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) q ⟨hq, T.val_eq v.lg γ⟩ D
    (by rw [e1]; exact hD) hqD
  unfold SC.EffAt at this ⊢
  rwa [proof_postE_wk, proof_postE_wk] at this

theorem _root_.SSA.Designated.SC.CEffReg.proof_case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure ξ.ctx (.sum A B)}
    {δ : Fx}
    {r₁ : CTm T (A :: Γ) ξ.c l .reg} {r₂ : CTm T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffReg Es L.wk r₁ (P.wk.and (Assn.inlTop v.lg)) δ)
    (h₂ : CEffReg Es L.wk r₂ (P.wk.and (Assn.inrTop v.lg)) δ) :
    CEffReg Es L (.case v r₁ r₂) P δ := fun π hπ γ q hq D hD hqD => by
  have hs := supp_val v.lg γ
  unfold SC.EffAt
  simp only [CTm.den]
  cases hv : I.val v.lg γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ π hπ (γ, a) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold SC.EffAt at this
    rwa [proof_postE_wk] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ π hπ (γ, b) q ⟨hq, (T.val_eq v.lg γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold SC.EffAt at this
    rwa [proof_postE_wk] at this

end Rules

end Ref

end SSA.Designated
