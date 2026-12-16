module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Equal.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Ref/Equal.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

universe u

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {Γ : Ctx S}

variable {l k k' : S.LTy}

theorem AgreeLabD16.proof_pair {M₁ : LTyRD16 I Γ k} {M₂ : LTyRD16 I Γ k'} {t t' : RTmD16 I Γ l (.lab k)}
    {s s' : RTmD16 I Γ l (.lab k')} (ht : AgreeLabD16 t t' M₁) (hs : AgreeLabD16 s s' M₂) :
    AgreeLabD16 (.pair t s) (.pair t' s') (.prod M₁ M₂) := fun γ e => by
  cases e with
  | inl e => exact ht γ e
  | inr e => exact hs γ e

theorem AgreeRegD16.proof_app {A : S.Ty} {P : AssnD16 I (A :: Γ)} {φ : Fx}
    {t t' : RTmD16 I Γ l (.lab (.arr A))}
    {v v' : Tm S .pure Γ A} (h : AgreeLabD16 t t' (.arr A P φ)) (hv : I.ValEq v v') :
    AgreeRegD16 (.app t v) (.app t' v') (P.subst v) := fun γ => by
  show I.M.Agree (t.den γ (I.val v γ)) (t'.den γ (I.val v' γ)) (P.sat (γ, I.val v γ))
  rw [← hv γ]
  exact h γ _

theorem AgreeRegD16.proof_let_ {A : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ A}
    {r r' : RTmD16 I (A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeRegD16 r r' (P.wk.and (AssnD16.eqTop v))) :
    AgreeRegD16 (.let_ v r) (.let_ v' r') P := fun γ => by
  show I.M.Agree (r.den (γ, I.val v γ)) (r'.den (γ, I.val v' γ)) (P.sat γ)
  rw [← hv γ]
  exact (h (γ, I.val v γ)).mono fun w hw => ⟨hw, rfl⟩

theorem AgreeRegD16.proof_letpair {A B : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ (.prod A B)}
    {r r' : RTmD16 I (B :: A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AgreeRegD16 r r' (P.wk.wk.and (AssnD16.pairTop v))) :
    AgreeRegD16 (.letpair v r) (.letpair v' r') P := fun γ => by
  show I.M.Agree (r.den ((γ, (I.val v γ).1), (I.val v γ).2))
    (r'.den ((γ, (I.val v' γ).1), (I.val v' γ).2)) (P.sat γ)
  rw [← hv γ]
  exact (h ((γ, (I.val v γ).1), (I.val v γ).2)).mono fun w hw => ⟨hw, rfl⟩

theorem AgreeRegD16.proof_case {A B : S.Ty} {P : AssnD16 I Γ} {v v' : Tm S .pure Γ (.sum A B)}
    {r₁ r₁' : RTmD16 I (A :: Γ) l .reg} {r₂ r₂' : RTmD16 I (B :: Γ) l .reg} (hv : I.ValEq v v')
    (h₁ : AgreeRegD16 r₁ r₁' (P.wk.and (AssnD16.inlTop v)))
    (h₂ : AgreeRegD16 r₂ r₂' (P.wk.and (AssnD16.inrTop v))) :
    AgreeRegD16 (.case v r₁ r₂) (.case v' r₁' r₂') P := fun γ => by
  simp only [RTmD16.den]
  rw [← hv γ]
  cases hval : I.val v γ with
  | inl a => exact (h₁ (γ, a)).mono fun w hw => ⟨hw, hval⟩
  | inr b => exact (h₂ (γ, b)).mono fun w hw => ⟨hw, hval⟩

section

variable (hE : I.mach.Equivariant) (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)

include hE hI hW1

theorem AgreeLabD16.proof_slet {M : LTyRD16 I Γ k} {K : LTyRD16 I Γ k'}
    {t t' : RTmD16 I Γ l (.lab k)} {s s' : RTmD16 I Γ k (.lab k')} (hs : TypLabD16 M s K)
    (htt : AgreeLabD16 t t' M) (hss : AgreeLabD16 s s' K) :
    AgreeLabD16 (.slet t s) (.slet t' s') K := fun γ e =>
  Machine.Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1)
    ((s.funSupports_den γ).apply e) ((s'.funSupports_den γ).apply e) (t.funSupports_den γ)
    (t'.funSupports_den γ) (M.supports_post γ) (hs γ e) (hss γ e) fun x => htt γ x

theorem AgreeRegD16.proof_slet {M : LTyRD16 I Γ k} {P : AssnD16 I Γ}
    {t t' : RTmD16 I Γ l (.lab k)} {r r' : RTmD16 I Γ k .reg} (hr : TypRegD16 M r P)
    (htt : AgreeLabD16 t t' M) (hrr : AgreeRegD16 r r' P) :
    AgreeRegD16 (.slet t r) (.slet t' r') P := fun γ =>
  Machine.Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1)
    (r.supports_den γ) (r'.supports_den γ) (t.funSupports_den γ)
    (t'.funSupports_den γ) (M.supports_post γ) (hr γ) (hrr γ) fun x => htt γ x

theorem AgreeLabD16.proof_fix {K : LTyRD16 I Γ k} {M : LTyRD16 I Γ k'}
    {s s' : RTmD16 I Γ l (.lab k)} {t t' : RTmD16 I Γ (.prod k k') (.lab k')}
    (ht : TypLabD16 (.prod K M) t M) (hss : AgreeLabD16 s s' K) (htt : AgreeLabD16 t t' M) :
    AgreeLabD16 (.fix s t) (.fix s' t') M := fun γ e => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hQI : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (sumPost (K.post γ) (M.post γ)) := by
    rw [← LTyRD16.post_prod]
    exact (LTyRD16.prod K M).supports_post γ
  have hc : ∀ x, I.M.Triple (t.den γ x) {h | (x, h) ∈ M.post γ}
      (sumPost (K.post γ) (M.post γ)) := fun x => by
    have := ht γ x
    rwa [LTyRD16.post_prod] at this
  show I.M.Agree (Tree.bind (Tree.dagger (t.den γ) e) (s.den γ))
    (Tree.bind (Tree.dagger (t'.den γ) e) (s'.den γ)) (M.at γ e)
  exact Machine.Agree.bind hM hN ((FunSupports.dagger (t.funSupports_den γ)).apply e)
    ((FunSupports.dagger (t'.funSupports_den γ)).apply e) (s.funSupports_den γ)
    (s'.funSupports_den γ) (K.supports_post γ)
    (Machine.Triple.dagger hM (t.funSupports_den γ) (K.supports_post γ) hQI hc e)
    (Machine.Agree.dagger hM hN (t.funSupports_den γ) (t'.funSupports_den γ)
      (K.supports_post γ) hQI hc (fun x => htt γ x) e) fun x => hss γ x

omit hE hI hW1 in
theorem proof_funSupports_contD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] (r : RTmD16 I (A :: Γ) l .reg)
    (γ : I.env Γ) (j : X → I.ty A) (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x) :
    FunSupports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) fun x => r.den (γ, j x) := by
  intro π hπ x
  have h : π • r.den (γ, j x) = r.den (π • ((γ, j x) : I.env (A :: Γ))) :=
    RTmD16.den_smul π r (γ, j x)
  rw [h]
  show r.den (π • γ, π • j x) = r.den (γ, j (π • x))
  rw [smul_eq_of_fixes_supp hπ, hj]

theorem proof_agree_stepD16 {A : S.Ty} {X : Type} [Nominal 𝔸 X] {c : I.T X}
    {r r' : RTmD16 I (A :: Γ) l .reg} {P' : AssnD16 I (A :: Γ)} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm 𝔸) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) c) {Pre : Set W}
    (hT : I.M.Triple c Pre {q | q.2 ∈ P'.sat (γ, j q.1)}) (hr : AgreeRegD16 r r' P') :
    I.M.Agree (Tree.bind c fun x => r.den (γ, j x)) (Tree.bind c fun x => r'.den (γ, j x))
      Pre :=
  Machine.Agree.bind (Machine.withGhost_equivariant hE) (Machine.withGhost_noInvent hI hW1)
    hc hc (proof_funSupports_contD16 r γ j hj) (proof_funSupports_contD16 r' γ j hj) (supports_postOfD16 P' γ j hj)
    hT (Machine.Agree.refl _ _) fun x => hr (γ, j x)

theorem AgreeRegD16.proof_exhale {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r r' : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : AgreeRegD16 r r' (F.wk.and (AssnD16.eqTop e))) :
    AgreeRegD16 (.exhale A P r) (.exhale A P r') ((P.subst e).star F) := fun γ =>
  proof_agree_stepD16 hE hI hW1 (P' := F.wk.and (AssnD16.eqTop e)) γ id (fun _ _ => rfl)
    (supports_exhaleD16 P γ)
    (triple_exhale (M₀ := I.mach) hW1 (hdet γ) (I.val e γ) (F.supports γ)).1 hr

theorem AgreeRegD16.proof_observe {A : S.Ty} {P : AssnD16 I (A :: Γ)} {F : AssnD16 I Γ}
    {r r' : RTmD16 I (A :: Γ) l .reg} (e : Tm S .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : AgreeRegD16 r r' (((P.subst e).star F).wk.and (AssnD16.eqTop e))) :
    AgreeRegD16 (.observe A P r) (.observe A P r') ((P.subst e).star F) := fun γ => by
  have hPe : ((P.subst e).star F).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w ⟨h, f, hh, _, hj⟩ => ⟨h, f, hh, trivial, hj⟩
  exact proof_agree_stepD16 hE hI hW1 (P' := ((P.subst e).star F).wk.and (AssnD16.eqTop e)) γ id
    (fun _ _ => rfl) (supports_observeD16 P γ)
    (triple_observe (M₀ := I.mach) hW1 (hfun γ) (I.val e γ) (((P.subst e).star F).supports γ)
      hPe).1 hr

omit hI hW1 in
theorem proof_triple_new_freshD16 (P : AssnD16 I Γ) (γ : I.env Γ) :
    I.M.Triple I.new (P.sat γ)
      {q | q.2 ∈ (P.wk.and (AssnD16.fresh (A := .base I.loc))).sat (γ, I.ofName q.1)} := by
  let j : 𝔸 → I.ty (.base I.loc) := fun x => I.ofName x
  have hj : ∀ (π : FinPerm 𝔸) (x : 𝔸), j (π • x) = π • j x := I.ofName_smul
  have hsub : ∀ x : 𝔸, supp (𝔸 := 𝔸) (j x) ⊆ {x} := fun x => by
    rw [← supp_name x]
    exact supp_subset fun π hπ => by rw [← hj, smul_eq_of_fixes_supp hπ]
  exact Machine.Triple.conseq (Machine.withGhost_equivariant hE)
    (supports_newPost (P.supports γ) (supp γ))
    (supports_postOfD16 (P.wk.and AssnD16.fresh) γ j hj)
    (triple_new (M₀ := I.mach) (El := TyDen I.base) (P.supports γ) (supp γ)).1
    (le_refl _) (fun q hq => ⟨hq.1, Finset.disjoint_left.2 fun a ha hγ => by
      have := hsub q.1 ha
      rw [Finset.mem_singleton] at this
      exact hq.2 (this ▸ hγ)⟩)

theorem AgreeRegD16.proof_new {P : AssnD16 I Γ} {r r' : RTmD16 I (.base I.loc :: Γ) l .reg}
    (hr : AgreeRegD16 r r' (P.wk.and AssnD16.fresh)) : AgreeRegD16 (.new r) (.new r') P := fun γ => by
  let j : 𝔸 → I.ty (.base I.loc) := fun x => I.ofName x
  have hj : ∀ (π : FinPerm 𝔸) (x : 𝔸), j (π • x) = π • j x := I.ofName_smul
  have hc : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) I.new := fun π _ => I.smul_new π
  have hT : I.M.Triple I.new (P.sat γ)
      {q | q.2 ∈ (P.wk.and (AssnD16.fresh (A := .base I.loc))).sat (γ, j q.1)} :=
    proof_triple_new_freshD16 hE P γ
  exact proof_agree_stepD16 hE hI hW1 (X := 𝔸) (c := I.new) (P' := P.wk.and AssnD16.fresh) γ j hj hc hT hr

theorem AgreeRegD16.proof_op {f : S.EOp} (sp : SpecD16 I f) {fr : Prop} (hsp : sp.Valid fr)
    {v v' : Tm S .pure Γ (S.esrc f)} (e : Tm S .pure Γ sp.G) {F : AssnD16 I Γ}
    {r r' : RTmD16 I (S.etrg f :: Γ) l .reg} (hv : I.ValEq v v')
    (hr : AgreeRegD16 r r' ((sp.postAt v e).star F.wk)) :
    AgreeRegD16 (.op f v r) (.op f v' r') ((sp.preAt v e).star F) := fun γ => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have h0 : I.M.Triple (I.act f (I.val v γ)) (((sp.preAt v e).star F).sat γ)
      {q | q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
    (holds_act_frameD16 hE hI hW1 (m := .part) sp hsp (ro := False) (det := False)
      False.elim False.elim v e F γ).1
  have hQ : Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) {q : I.ty (S.etrg f) × W |
      q.2 ∈ ((sp.postAt v e).star F.wk).sat (γ, q.1) ∧
        (fr → Disjoint (supp (𝔸 := 𝔸) q.1) (supp γ))} :=
    supports_set fun π hπ q hq => ⟨Supports.smul_mem
      (supports_postOfD16 ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl) hπ (p := q) hq.1,
      fun hfr => disjoint_smul_of_fixes hπ (hq.2 hfr)⟩
  have key : ∀ a' : I.ty (S.esrc f), a' = I.val v γ →
      I.M.Agree (Tree.bind (I.act f (I.val v γ)) fun a => r.den (γ, a))
        (Tree.bind (I.act f a') fun a => r'.den (γ, a)) (((sp.preAt v e).star F).sat γ) := by
    rintro _ rfl
    exact proof_agree_stepD16 hE hI hW1 (P' := (sp.postAt v e).star F.wk) γ id (fun _ _ => rfl)
      (supports_actD16 v γ)
      (Machine.Triple.conseq hM hQ
        (supports_postOfD16 ((sp.postAt v e).star F.wk) γ id fun _ _ => rfl) h0 (le_refl _)
        fun q hq => hq.1) hr
  have e1 : (RTmD16.op f v r).den γ = Tree.bind (I.act f (I.val v γ)) fun a => r.den (γ, a) := rfl
  have e2 : (RTmD16.op f v' r').den γ = Tree.bind (I.act f (I.val v' γ)) fun a => r'.den (γ, a) :=
    rfl
  rw [e1, e2]
  exact key _ (hv γ).symm

end

end Ref

end SSA
