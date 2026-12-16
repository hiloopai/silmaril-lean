module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.EffValid.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

variable (Es : EffSem I)

variable {Es}

section Laws

variable {l k k' : S.LTy} {L : LTyR T.parts Γ l} {π : Pred}

theorem EffAtRev.proof_bind (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyR T.parts Γ k} {γ : I.env Γ} {D : Finset 𝔸}
    {c : T.Tr (I.lab k)} {d : I.lab k → T.Tr (I.lab l)} {q : LPart 𝔸 W T.Fml}
    (hd : FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) d) (hD : supp γ ⊆ D) (hq : supp q.1 ⊆ D)
    (hc : EffAtRev Es π M γ D c q)
    (hk : ∀ (x : I.lab k), (M.fx x).has π → ∀ q' ∈ M.at γ x, ∀ D' : Finset 𝔸,
      supp γ ∪ supp x ⊆ D' → supp q'.1 ⊆ D' → EffAtRev Es π L γ D' (d x) q') :
    EffAtRev Es π L γ D (Tree.bind c d) q := by
  refine Machine.PiSafeRev.bind (Es.laws π) hd hD (hc.names hW1 hq) fun D' x p' hDD hx hm => ?_
  obtain ⟨⟨⟨O, hO, hro⟩, hπ⟩, hp'⟩ := hm
  have := hk x hπ (p', q.2.set O) hO D'
    (Finset.union_subset (hD.trans hDD) (supp_of_supports_ret hx)) hp'
  unfold EffAtRev at this
  rwa [postE_set _ _ _ _ _ hro] at this

theorem EffAtRev.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {γ : I.env Γ}
    {D : Finset 𝔸} {c : T.Tr (I.lab l)} {q f qf : LPart 𝔸 W T.Fml}
    (h : EffAtRev Es π L γ D c q) {F : CAssn T Γ} (hf : f ∈ F.sat γ) (hj : Join q f qf) :
    EffAtRev Es π (L.star F) γ D c qf := by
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

theorem CEffLabRev.proof_stoup (L : LTyR T.parts Γ l) : CEffLabRev Es L .stoup L :=
  fun π γ e hπ q hq D hD _ => by
    obtain ⟨O, hO⟩ := q.2.exists_set
    refine Machine.piSafe_retRev (supports_ret_of (Finset.subset_union_right.trans hD))
      ((Es.laws π).ret _ _ _) ⟨⟨O, ?_, fun _ => hO⟩, hπ⟩
    show ((q.1, q.2.set O) : LPart 𝔸 W T.Fml) ∈ L.at γ e
    rw [hO]
    exact hq

theorem CEffLabRev.proof_pair {M₁ : LTyR T.parts Γ k} {M₂ : LTyR T.parts Γ k'}
    {t : CTm T Γ l (.lab k)} {s : CTm T Γ l (.lab k')} (ht : CEffLabRev Es L t M₁)
    (hs : CEffLabRev Es L s M₂) : CEffLabRev Es L (.pair t s) (.prod M₁ M₂) :=
  fun π γ e hπ q hq D hD hqD => by
    cases e with
    | inl e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
      exact ht π γ e hπ q hq D (by rw [← e1]; exact hD) hqD
    | inr e =>
      have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
      exact hs π γ e hπ q hq D (by rw [← e1]; exact hD) hqD

theorem CEffLabRev.proof_lam {A : S.Ty} {P : CAssn T (A :: Γ)} {r : CTm T (A :: Γ) l .reg} {φ : Fx}
    (h : CEffRegRev Es L.wk r P φ) : CEffLabRev Es L (.lam r) (.arr A P φ) :=
  fun π γ a hπ q hq D hD hqD => by
    have := h π hπ (γ, a) q hq D (by rw [supp_cons]; exact hD) hqD
    unfold EffAtRev at this ⊢
    rwa [postE_wk] at this

theorem CEffLabRev.proof_frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyR T.parts Γ k} {t : CTm T Γ l (.lab k)} (h : CEffLabRev Es L t M) (F : CAssn T Γ) :
    CEffLabRev Es (L.star F) t (M.star F) := fun π γ e hπ q hq D hD hqD => by
  rw [LTyR.at_star] at hq
  rw [LTyR.fx_star] at hπ
  obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
  exact (h π γ e hπ q₁ hq₁ D hD ((supp_left_of_join hW1 hj).trans hqD)).proof_frame hW1 hLoc hf hj

theorem CEffLabRev.proof_fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ k'}
    {s : CTm T Γ l (.lab k)} {t : CTm T Γ (.prod k k') (.lab k')} (hs : CEffLabRev Es L s K)
    (ht : CEffLabRev Es (.prod K M) t M) : CEffLabRev Es L (.fix s t) M :=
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
      refine Machine.PiSafeRev.conseq (h1.names hW1 hp) (fun D'' y hy => ?_) fun _ => subset_rfl
      obtain ⟨hy1, hy2⟩ := hy
      have hy1' : y ∈ postE (LTyR.prod K M) γ q.2 π := by
        rw [← postE_set _ _ _ _ _ hro]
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
    unfold EffAtRev at this
    rwa [postE_set _ _ _ _ _ hro] at this

theorem CEffRegRev.proof_app {A : S.Ty} {P : CAssn T (A :: Γ)} {φ : Fx}
    {t : CTm T Γ l (.lab (.arr A))} (h : CEffLabRev Es L t (.arr A P φ)) (v : Tm S .pure Γ A) :
    CEffRegRev Es L (.app t v) (P.subst v) φ := fun π hπ γ q hq D hD hqD => by
  have hq' : q ∈ P.sat (γ, T.parts.val v γ) := hq
  rw [T.val_eq] at hq'
  exact h π γ (I.val v γ) hπ q hq' D (Finset.union_subset hD ((supp_val v γ).trans hD)) hqD

theorem CEffRegRev.proof_let_ {A : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ A} {δ : Fx}
    {r : CTm T (A :: Γ) l .reg} (h : CEffRegRev Es L.wk r (P.wk.and (Assn.eqTop v)) δ) :
    CEffRegRev Es L (.let_ v r) P δ := fun π hπ γ q hq D hD hqD => by
  have := h π hπ (γ, I.val v γ) q ⟨hq, (T.val_eq v γ).symm⟩ D
    (by rw [supp_cons_val]; exact hD) hqD
  unfold EffAtRev at this ⊢
  rwa [postE_wk] at this

theorem CEffRegRev.proof_letpair {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.prod A B)} {δ : Fx}
    {r : CTm T (B :: A :: Γ) l .reg}
    (h : CEffRegRev Es L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) δ) :
    CEffRegRev Es L (.letpair v r) P δ := fun π hπ γ q hq D hD hqD => by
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
  have := h π hπ ((γ, (I.val v γ).1), (I.val v γ).2) q ⟨hq, T.val_eq v γ⟩ D
    (by rw [e1]; exact hD) hqD
  unfold EffAtRev at this ⊢
  rwa [postE_wk, postE_wk] at this

theorem CEffRegRev.proof_case {A B : S.Ty} {P : CAssn T Γ} {v : Tm S .pure Γ (.sum A B)} {δ : Fx}
    {r₁ : CTm T (A :: Γ) l .reg} {r₂ : CTm T (B :: Γ) l .reg}
    (h₁ : CEffRegRev Es L.wk r₁ (P.wk.and (Assn.inlTop v)) δ)
    (h₂ : CEffRegRev Es L.wk r₂ (P.wk.and (Assn.inrTop v)) δ) :
    CEffRegRev Es L (.case v r₁ r₂) P δ := fun π hπ γ q hq D hD hqD => by
  have hs := supp_val v γ
  unfold EffAtRev
  simp only [CTm.den]
  cases hv : I.val v γ with
  | inl a =>
    have e1 : supp (𝔸 := 𝔸) a ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inl a : I.ty (.sum A B)) = supp a := supp_inl a
      rwa [e2] at hs
    have := h₁ π hπ (γ, a) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold EffAtRev at this
    rwa [postE_wk] at this
  | inr b =>
    have e1 : supp (𝔸 := 𝔸) b ⊆ supp γ := by
      rw [hv] at hs
      have e2 : supp (𝔸 := 𝔸) (Sum.inr b : I.ty (.sum A B)) = supp b := supp_inr b
      rwa [e2] at hs
    have := h₂ π hπ (γ, b) q ⟨hq, (T.val_eq v γ).trans hv⟩ D
      (by rw [supp_cons]; exact Finset.union_subset hD (e1.trans hD)) hqD
    unfold EffAtRev at this
    rwa [postE_wk] at this

end Rules

end Ref

end SSA
