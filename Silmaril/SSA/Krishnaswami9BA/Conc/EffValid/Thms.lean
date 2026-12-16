module

public import Silmaril.SSA.Krishnaswami9BA.Conc.EffValid.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.Conc.EffValid

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/EffValid.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {ξ : Comp Γ}

variable (Es : EffSemD16 I)

variable {Es}

section Rules

variable {l k k' : S.LTy} {L : LTyRD16 T.parts Γ l}

/-! ### Label terms -/

/-- stoup-var -/
theorem CEffLab9BA.stoup (L : LTyRD16 T.parts Γ l) : CEffLab9BA (ξ := ξ) Es L .stoup L :=
  CEffLab9BA.proof_stoup L

theorem CEffLab9BA.fst {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} (h : CEffLab9BA Es L t (.prod M₁ M₂)) :
    CEffLab9BA Es L (.fst t) M₁ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inl e : I.lab (.prod k k')) = supp e := supp_inl e
  exact h π γ (.inl e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLab9BA.snd {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab (.prod k k'))} (h : CEffLab9BA Es L t (.prod M₁ M₂)) :
    CEffLab9BA Es L (.snd t) M₂ := fun π γ e hπ q hq D hD hqD => by
  have e1 : supp (𝔸 := 𝔸) (Sum.inr e : I.lab (.prod k k')) = supp e := supp_inr e
  exact h π γ (.inr e) hπ q hq D (by rw [e1]; exact hD) hqD

theorem CEffLab9BA.pair {M₁ : LTyRD16 T.parts Γ k} {M₂ : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ l (.lab k')} (ht : CEffLab9BA Es L t M₁)
    (hs : CEffLab9BA Es L s M₂) : CEffLab9BA Es L (.pair t s) (.prod M₁ M₂) :=
  CEffLab9BA.proof_pair ht hs

theorem CEffLab9BA.top : CEffLab9BA (ξ := ξ) Es L .top .top := fun _ _ e => e.elim

/-- ⇒-intro -/
theorem CEffLab9BA.lam {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {r : CTm9BA T (A :: Γ) ξ.c l .reg} {φ : Fx}
    (h : CEffReg9BA Es L.wk r P φ) : CEffLab9BA Es L (.lam r) (.arr A P φ) :=
  CEffLab9BA.proof_lam h

/-- sub: the assertion of a label is contravariant and its effect is covariant. -/
theorem CEffLab9BA.sub {M M' : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M)
    (hM : ∀ γ e, M'.at γ e ⊆ M.at γ e)
    (hfx : ∀ γ e, (M'.at γ e).Nonempty → (M.fx e).le (M'.fx e)) : CEffLab9BA Es L t M' :=
  fun π γ e hπ q hq D hD hqD => h π γ e ((hfx γ e ⟨q, hq⟩).has hπ) q (hM γ e hq) D hD hqD

theorem CEffLab9BA.narrow {L' : LTyRD16 T.parts Γ l} {M : LTyRD16 T.parts Γ k}
    {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffLab9BA Es L' t M :=
  fun π γ e hπ q hq D hD hqD =>
    (h π γ e hπ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

theorem CEffLab9BA.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a)
    {M : LTyRD16 T.parts Γ k} {t : CTm9BA T Γ ξ l (.lab k)} (h : CEffLab9BA Es L t M) (F : CAssnD16 T Γ) :
    CEffLab9BA Es (L.star F) t (M.star F) :=
  CEffLab9BA.proof_frame hW1 hLoc h F

/-- stoup-let, for a label term -/
theorem CEffLab9BA.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k} {K : LTyRD16 T.parts Γ k'}
    {t : CTm9BA T Γ ξ l (.lab k)} {s : CTm9BA T Γ ξ k (.lab k')} (ht : CEffLab9BA Es L t M)
    (hs : CEffLab9BA Es M s K) : CEffLab9BA Es L (.slet t s) K := fun π γ e hπ q hq D hD hqD =>
  EffAtD16.bind hW1 (t.funSupports_den γ) (Finset.subset_union_left.trans hD) hqD
    (hs π γ e hπ q hq D hD hqD) fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

/-- fix: the body is checked against `M` assuming `M`. -/
theorem CEffLab9BA.fix (hW1 : NomSepAlg.W1 𝔸 W) {K : LTyRD16 T.parts Γ k} {M : LTyRD16 T.parts Γ k'}
    {s : CTm9BA T Γ ξ l (.lab k)} {t : CTm9BA T Γ ξ (.prod k k') (.lab k')} (hs : CEffLab9BA Es L s K)
    (ht : CEffLab9BA Es (.prod K M) t M) : CEffLab9BA Es L (.fix s t) M :=
  CEffLab9BA.proof_fix hW1 hs ht

/-! ### Regions -/

/-- jump -/
theorem CEffReg9BA.app {A : S.Ty} {P : CAssnD16 T (A :: Γ)} {φ : Fx}
    {t : CTm9BA T Γ ξ l (.lab (.arr A))} (h : CEffLab9BA Es L t (.arr A P φ)) (v : Tm S .pure ξ.ctx A) :
    CEffReg9BA Es L (.app t v) (P.subst v.lg) φ :=
  CEffReg9BA.proof_app h v

theorem CEffReg9BA.let_ {A : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx A} {δ : Fx}
    {r : CTm9BA T (A :: Γ) ξ.c l .reg} (h : CEffReg9BA Es L.wk r (P.wk.and (AssnD16.eqTop v.lg)) δ) :
    CEffReg9BA Es L (.let_ v r) P δ :=
  CEffReg9BA.proof_let_ h

theorem CEffReg9BA.letpair {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.prod A B)} {δ : Fx}
    {r : CTm9BA T (B :: A :: Γ) ξ.c.c l .reg}
    (h : CEffReg9BA Es L.wk.wk r (P.wk.wk.and (AssnD16.pairTop v.lg)) δ) :
    CEffReg9BA Es L (.letpair v r) P δ :=
  CEffReg9BA.proof_letpair h

theorem CEffReg9BA.case {A B : S.Ty} {P : CAssnD16 T Γ} {v : Tm S .pure ξ.ctx (.sum A B)} {δ : Fx}
    {r₁ : CTm9BA T (A :: Γ) ξ.c l .reg} {r₂ : CTm9BA T (B :: Γ) ξ.c l .reg}
    (h₁ : CEffReg9BA Es L.wk r₁ (P.wk.and (AssnD16.inlTop v.lg)) δ)
    (h₂ : CEffReg9BA Es L.wk r₂ (P.wk.and (AssnD16.inrTop v.lg)) δ) :
    CEffReg9BA Es L (.case v r₁ r₂) P δ :=
  CEffReg9BA.proof_case h₁ h₂

theorem CEffReg9BA.abort {P : CAssnD16 T Γ} {δ : Fx} (v : Tm S .pure ξ.ctx .zero) :
    CEffReg9BA Es L (.abort v) P δ := fun _ _ γ => (I.val v.lg γ).elim

/-- conseq -/
theorem CEffReg9BA.conseq {P P' : CAssnD16 T Γ} {δ : Fx} {r : CTm9BA T Γ ξ l .reg}
    (h : CEffReg9BA Es L r P δ) (hP : P'.Entails P) : CEffReg9BA Es L r P' δ :=
  fun π hπ γ q hq D hD hqD => h π hπ γ q (hP γ hq) D hD hqD

/-- sub-effect: a region with the predicates of `δ` has those of an effect above it. -/
theorem CEffReg9BA.subEff {P : CAssnD16 T Γ} {δ δ' : Fx} {r : CTm9BA T Γ ξ l .reg}
    (h : CEffReg9BA Es L r P δ) (hle : δ.le δ') : CEffReg9BA Es L r P δ' :=
  fun π hπ => h π (hle.has hπ)

theorem CEffReg9BA.narrow {L' : LTyRD16 T.parts Γ l} {P : CAssnD16 T Γ} {δ : Fx} {r : CTm9BA T Γ ξ l .reg}
    (h : CEffReg9BA Es L r P δ) (hL : ∀ γ e, L.at γ e ⊆ L'.at γ e)
    (hfx : ∀ γ e, (L.at γ e).Nonempty → (L'.fx e).le (L.fx e)) : CEffReg9BA Es L' r P δ :=
  fun π hπ γ q hq D hD hqD =>
    (h π hπ γ q hq D hD hqD).narrow (hL γ) fun e hne h1 => (hfx γ e hne).has h1

/-- The rule `∨`. -/
theorem CEffReg9BA.or {P P' : CAssnD16 T Γ} {δ : Fx} {r : CTm9BA T Γ ξ l .reg} (h : CEffReg9BA Es L r P δ)
    (h' : CEffReg9BA Es L r P' δ) : CEffReg9BA Es L r (P.or P') δ :=
  fun π hπ γ q hq D hD hqD =>
    hq.elim (fun h1 => h π hπ γ q h1 D hD hqD) fun h1 => h' π hπ γ q h1 D hD hqD

/-- The rule `⊥`. -/
theorem CEffReg9BA.bot {δ : Fx} {r : CTm9BA T Γ ξ l .reg} : CEffReg9BA Es L r .bot δ :=
  fun _ _ _ _ hq => hq.elim

/-- frame -/
theorem CEffReg9BA.frame (hW1 : NomSepAlg.W1 𝔸 W) (hLoc : ∀ a, I.mach.LocalAct a) {P : CAssnD16 T Γ}
    {δ : Fx} {r : CTm9BA T Γ ξ l .reg} (h : CEffReg9BA Es L r P δ) (F : CAssnD16 T Γ) :
    CEffReg9BA Es (L.star F) r (P.star F) δ :=
  fun π hπ γ q hq D hD hqD => by
    obtain ⟨q₁, f, hq₁, hf, hj⟩ := hq
    exact (h π hπ γ q₁ hq₁ D hD ((supp_left_of_joinD16 hW1 hj).trans hqD)).frame hW1 hLoc hf hj

/-- stoup-let, for a region: the region has the predicate, and each label that it reaches with the
predicate is checked. -/
theorem CEffReg9BA.slet (hW1 : NomSepAlg.W1 𝔸 W) {M : LTyRD16 T.parts Γ k} {P : CAssnD16 T Γ} {δ : Fx}
    {t : CTm9BA T Γ ξ l (.lab k)} {r : CTm9BA T Γ ξ k .reg} (ht : CEffLab9BA Es L t M)
    (hr : CEffReg9BA Es M r P δ) : CEffReg9BA Es L (.slet t r) P δ :=
  fun π hπ γ q hq D hD hqD =>
    EffAtD16.bind hW1 (t.funSupports_den γ) hD hqD (hr π hπ γ q hq D hD hqD)
      fun x hx q' hq' D' hD' hqD' => ht π γ x hx q' hq' D' hD' hqD'

end Rules

end Ref

end SSA
