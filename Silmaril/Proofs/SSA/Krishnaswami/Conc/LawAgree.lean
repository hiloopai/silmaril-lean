module

public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

theorem SafeD.proof_first_step {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D (Tree.thrF (Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧ ∀ B b w', M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint B D →
      M.SafeD sem Q Sp (D ∪ supp p.1 ∪ supp (b, w')) (Tree.thrF (κ b)) (w', p.2) := by
  have e : Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) κ = Tree.node ⟨k, v⟩ κ := by
    rw [Tree.op, Tree.bind_node]
    congr 1
    funext r
    rw [Tree.ret_bind]
  rw [e, Tree.thrF_node_mk] at hs
  obtain ⟨hnf, hst⟩ := hs.unfold.base k v _ rfl emp p.1 (join_emp p.1)
  refine ⟨hnf, fun B b w' hstep hd => ?_⟩
  obtain ⟨h', hj', hr⟩ := hst B b w' hstep hd
  obtain rfl := join_func (join_emp h') hj'
  exact hr

end Machine

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy}

theorem proof_den_observe {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.observe A P r).den γ =
      Tree.bind (Tree.thrF (I.observe A (P.fam γ))) ((CTm.lam r).den γ) := by
  simp only [CTm.den]

theorem proof_den_exhale {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.exhale A P r).den γ =
      Tree.bind (Tree.thrF (I.exhale A (P.fam γ))) ((CTm.lam r).den γ) := by
  simp only [CTm.den]

theorem proof_den_inhale {A : S.Ty} (P : Assn I (A :: Γ)) (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.inhale A P r).den γ =
      Tree.bind (Tree.thrF (I.inhale A (P.fam γ))) ((CTm.lam r).den γ) := by
  simp only [CTm.den]

theorem proof_den_new (r : CTm T (.base I.loc :: Γ) l .reg) (γ : I.env Γ) :
    (CTm.new r).den γ = Tree.bind (Tree.thrF I.new) fun x => r.den (γ, I.ofName x) := by
  simp only [CTm.den]

theorem proof_den_op {f : S.EOp} (v : Tm S .pure Γ (S.esrc f)) (r : CTm T (S.etrg f :: Γ) l .reg)
    (γ : I.env Γ) :
    (CTm.op f v r).den γ =
      Tree.bind (Tree.thrF (I.act f (I.val v γ))) ((CTm.lam r).den γ) := by
  simp only [CTm.den]

theorem proof_supp_state_sub {q : Part 𝔸 W T.Fml} {D : Finset 𝔸} (h : supp q ⊆ D) : supp q.1 ⊆ D :=
  fun a ha => h (by
    rw [show q = (q.1, q.2) from rfl, supp_prod]
    exact Finset.mem_union_left _ ha)

theorem proof_state_mem_star {P : Assn I Γ} {F : CAssn T Γ} {γ : I.env Γ} {q : LPart 𝔸 W T.Fml}
    (hq : q ∈ ((liftA T P).star F).sat γ) : q.1.1 ∈ SepAlg.star (P.sat γ) Set.univ := by
  obtain ⟨q₁, f, h1, -, hj⟩ := hq
  exact ⟨q₁.1.1, f.1.1, (mem_liftA.1 h1).1, trivial, (lpart_join_iff.1 hj).1⟩

theorem proof_funSupports_lam {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) {D : Finset 𝔸}
    (hD : supp γ ⊆ D) : FunSupports (↑D : Set 𝔸) ((CTm.lam r).den γ) :=
  (CTm.funSupports_den (.lam r) γ).mono (Finset.coe_subset.2 hD)

theorem proof_agreeAt_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAt (.observe A P r) (r.subst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ), (CTm.lam r).den γ,
    proof_den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I) e γ).trans hD), proof_funSupports_lam r γ hD,
    fun _ _ => ?_⟩
  · rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  · exact Machine.agreeNom_observe hW1 (hf γ) (proof_state_mem_star (P := P.subst e) (hR γ hq)) D

theorem proof_agreeAt_exhaleWeaken (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate) :
    AgreeAt (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty A, inferInstance, I.exhale A (P'.fam γ), I.exhale A (P.fam γ), (CTm.lam r).den γ,
    proof_den_exhale P' r γ, proof_den_exhale P r γ,
    (supports_exhale P' γ).mono (Finset.coe_subset.2 hD),
    (supports_exhale P γ).mono (Finset.coe_subset.2 hD), proof_funSupports_lam r γ hD,
    fun _ _ => ?_⟩
  exact Machine.agreeNom_exhale_weaken hW1 (fun a => hPP' (γ, a)) (hd' γ) (e := I.val e γ)
    (proof_state_mem_star (P := P.subst e) hq) ((P.supp_fam γ).trans hD) ((P'.supp_fam γ).trans hD)

theorem proof_agreeAt_newDiscard (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T Γ l .reg) : AgreeAt (.new r.wk) r P := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind I.new fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [proof_den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      (fun π _ => I.smul_new π)
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : 𝔸 => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_new_discard hW1 D _

theorem proof_safeRet_exhale_inv (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W}
    (hd : 𝓟.Determinate) {X : Type} [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    ∃ (e : I.ty A) (p₀ w₀ : W), p₀ ∈ 𝓟.sat e ∧ Join w₀ p₀ p.1 ∧
      Pool.SafeRet I.Mt T.sem (D ∪ supp p.1 ∪ supp (e, w₀)) (Tree.thrF (κ e)) (w₀, p.2) := by
  obtain ⟨hnf, hst⟩ := Machine.SafeD.proof_first_step (M := I.Mt) (k := .inr (.exhale A)) (v := 𝓟) hs
  have hne : exhaleSet 𝓟 p.1 ≠ ∅ := fun h0 =>
    hnf ((Machine.withGhostT_step_exhale (M₀ := I.mach) hd p.1).trans (by
      rw [h0]
      unfold orFault
      split
      · rfl
      · exact absurd rfl ‹_›))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, w₀, p₀, hj, hp, -⟩ := ho
  exact ⟨e, p₀, w₀, hp, hj, hst ∅ e w₀
    ⟨_, Machine.withGhostT_step_exhale_of hW1 hd hj hp, rfl, Finset.empty_subset _,
      Finset.disjoint_empty_left _⟩ (Finset.disjoint_empty_left _)⟩

theorem proof_safeRet_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ := by
  obtain ⟨hnf, -⟩ := Machine.SafeD.proof_first_step (M := I.Mt) (k := .inr (.observe A)) (v := 𝓟) hs
  have hne : observeSet 𝓟 p.1 ≠ ∅ := fun h0 =>
    hnf ((Machine.withGhostT_step_observe (M₀ := I.mach) hf p.1).trans (by
      rw [h0]
      unfold orFault
      split
      · rfl
      · exact absurd rfl ‹_›))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, w₀, p₀, hj, hp, -⟩ := ho
  exact ⟨e, p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_safeRet_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none := by
  obtain ⟨hnf, -⟩ := Machine.SafeD.proof_first_step (M := I.Mt) (k := .inl f) (v := a) hs
  have e := Machine.only_step_of (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (a := ActSig.Act.mk (S := I.sig) (.inl f) a) trivial p.1
  exact fun h1 => hnf (e.trans h1)

theorem proof_bind_two {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₁) (fun x => Tree.bind (Tree.thrF t₂) fun y => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₁ fun x => Tree.bind t₂ fun y => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_bind_two' {X₁ X₂ Y : Type} (t₁ : I.T X₁) (t₂ : I.T X₂) (K : X₁ × X₂ → T.Tr Y) :
    Tree.bind (Tree.thrF t₂) (fun y => Tree.bind (Tree.thrF t₁) fun x => K (x, y)) =
      Tree.bind (Tree.thrF (Tree.bind t₂ fun y => Tree.bind t₁ fun x => Tree.ret (x, y))) K := by
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext y
  rw [Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext x
  rw [Tree.thrF_ret, Tree.ret_bind]

theorem proof_supports_two {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₁ fun x => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
  have hk : FunSupports (↑D : Set 𝔸)
      (fun x : X₁ => Tree.bind t₂ fun y => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
    intro π hπ x
    rw [Tree.smul_bind, h₂ π hπ]
    congr 1
    funext y
    rw [Tree.smul_ret]
    show Tree.ret (π • x, π • π⁻¹ • y) = _
    rw [smul_inv_smul]
  have h := Tree.supports_bind h₁ hk
  rwa [Set.union_self] at h

theorem proof_supports_two' {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂] {t₁ : I.T X₁} {t₂ : I.T X₂}
    {D : Finset 𝔸} (h₁ : Supports (↑D : Set 𝔸) t₁) (h₂ : Supports (↑D : Set 𝔸) t₂) :
    Supports (↑D : Set 𝔸)
      (Tree.bind t₂ fun y => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
  have hk : FunSupports (↑D : Set 𝔸)
      (fun y : X₂ => Tree.bind t₁ fun x => (Tree.ret (x, y) : I.T (X₁ × X₂))) := by
    intro π hπ y
    rw [Tree.smul_bind, h₁ π hπ]
    congr 1
    funext x
    rw [Tree.smul_ret]
    show Tree.ret (π • π⁻¹ • x, π • y) = _
    rw [smul_inv_smul]
  have h := Tree.supports_bind h₂ hk
  rwa [Set.union_self] at h

theorem proof_funSupports_ccont₂ {A B : S.Ty} {X₁ X₂ : Type} [Nominal 𝔸 X₁] [Nominal 𝔸 X₂]
    (r : CTm T (B :: A :: Γ) l .reg) (γ : I.env Γ) (j₁ : X₁ → I.ty A) (j₂ : X₂ → I.ty B)
    (hj₁ : ∀ (π : FinPerm 𝔸) x, j₁ (π • x) = π • j₁ x)
    (hj₂ : ∀ (π : FinPerm 𝔸) x, j₂ (π • x) = π • j₂ x) {D : Finset 𝔸} (hD : supp γ ⊆ D) :
    FunSupports (↑D : Set 𝔸)
      fun p : X₁ × X₂ => r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) := by
  intro π hπ p
  have h : π • r.den (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ)) =
      r.den (π • (((γ, j₁ p.1), j₂ p.2) : I.env (B :: A :: Γ))) := CTm.den_smul π r _
  rw [h]
  show r.den ((π • γ, π • j₁ p.1), π • j₂ p.2) = r.den ((γ, j₁ (π • p.1)), j₂ (π • p.2))
  rw [smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha)), hj₁, hj₂]

theorem proof_den_lam_apply {A : S.Ty} (r : CTm T (A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A) :
    (CTm.lam r).den γ a = r.den (γ, a) := by
  simp only [CTm.den]

theorem proof_den_swap {A B : S.Ty} (r : CTm T (B :: A :: Γ) l .reg) (γ : I.env Γ) (a : I.ty A)
    (b : I.ty B) : (r.ren Ren.swap).den (((γ, b), a) : I.env (A :: B :: Γ)) = r.den ((γ, a), b) := by
  rw [CTm.den_ren, Model.renEnv_swap]

theorem proof_supports_new (D : Finset 𝔸) : Supports (↑D : Set 𝔸) (I.new : I.T 𝔸) :=
  fun π _ => I.smul_new π

theorem proof_agreeAt_inhaleInhale (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg) :
    AgreeAt (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_inhale P γ).mono (Finset.coe_subset.2 hD)
  have sQ := (supports_inhale Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty A × I.ty B, inferInstance, _, _,
    fun p => r.den (((γ, p.1), p.2) : I.env (B :: A :: Γ)), ?_, ?_, proof_supports_two sP sQ,
    proof_supports_two' sP sQ, proof_funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD,
    fun _ _ => Machine.agreeNom_inhale_inhale hI hW1 ((P.supp_fam γ).trans hD)
      ((Q.supp_fam γ).trans hD) (proof_supp_state_sub hqD)⟩
  · rw [proof_den_inhale, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_lam_apply, proof_den_inhale, fam_wk]
    rfl
  · rw [proof_den_inhale, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_inhale, fam_wk]
    congr 1
    funext x
    rw [proof_den_lam_apply, proof_den_swap]

theorem proof_agreeAt_exhaleExhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate) :
    AgreeAt (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_exhale P γ).mono (Finset.coe_subset.2 hD)
  have sQ := (supports_exhale Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty A × I.ty B, inferInstance, _, _,
    fun p => r.den (((γ, p.1), p.2) : I.env (B :: A :: Γ)), ?_, ?_, proof_supports_two sP sQ,
    proof_supports_two' sP sQ, proof_funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD,
    fun t1 _ => ?_⟩
  · rw [proof_den_exhale, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_lam_apply, proof_den_exhale, fam_wk]
    rfl
  · rw [proof_den_exhale, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_exhale, fam_wk]
    congr 1
    funext x
    rw [proof_den_lam_apply, proof_den_swap]
  · obtain ⟨e, p₀, w₀, hp, hj, t1'⟩ := proof_safeRet_exhale_inv hW1 (hdP γ) t1
    obtain ⟨e', p₁, w₁, hp', hj', -⟩ := proof_safeRet_exhale_inv hW1 (hdQ γ) t1'
    exact Machine.agreeNom_exhale_exhale hE hI hW1 (hdP γ) (hdQ γ) ((P.supp_fam γ).trans hD)
      ((Q.supp_fam γ).trans hD) (proof_supp_state_sub hqD)
      ⟨p₀, w₀, hp, ⟨p₁, w₁, hp', trivial, join_comm hj'⟩, join_comm hj⟩

theorem proof_agreeAt_newCommOp (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sA := (supports_act (I := I) v γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty (S.etrg f), inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (S.etrg f :: .base I.loc :: Γ)), ?_, ?_,
    proof_supports_two (proof_supports_new D) sA, proof_supports_two' (proof_supports_new D) sA,
    proof_funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [proof_den_new, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_op, val_wk']
    rfl
  · rw [proof_den_op, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_new]
    congr 1
    funext x
    rw [proof_den_swap]
  · refine Machine.agreeNom_new_comm_act hE hI hW1 (hL _) ?_ (proof_supp_state_sub hqD)
      (proof_safeRet_act_inv t2)
    rw [ActSig.supp_act]
    exact (supp_val (I := I) v γ).trans hD

theorem proof_agreeAt_newCommInhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_inhale P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    proof_supports_two (proof_supports_new D) sP, proof_supports_two' (proof_supports_new D) sP,
    proof_funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ _ => Machine.agreeNom_new_comm_inhale hE hI hW1 ((P.supp_fam γ).trans hD)
      (proof_supp_state_sub hqD)⟩
  · rw [proof_den_new, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_inhale, fam_wk]
    rfl
  · rw [proof_den_inhale, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_new]
    congr 1
    funext x
    rw [proof_den_swap]

theorem proof_agreeAt_newCommExhale (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate) :
    AgreeAt (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_exhale P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    proof_supports_two (proof_supports_new D) sP, proof_supports_two' (proof_supports_new D) sP,
    proof_funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [proof_den_new, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_exhale, fam_wk]
    rfl
  · rw [proof_den_exhale, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_new]
    congr 1
    funext x
    rw [proof_den_swap]
  · obtain ⟨e, p₀, w₀, hp, hj, -⟩ := proof_safeRet_exhale_inv hW1 (hd γ) t2
    exact Machine.agreeNom_new_comm_exhale hE hI hW1 (hd γ) ((P.supp_fam γ).trans hD)
      (proof_supp_state_sub hqD) ⟨p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_agreeAt_newCommObserve (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional) :
    AgreeAt (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_observe P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    proof_supports_two (proof_supports_new D) sP, proof_supports_two' (proof_supports_new D) sP,
    proof_funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [proof_den_new, ← proof_bind_two]
    congr 1
    funext x
    rw [proof_den_observe, fam_wk]
    rfl
  · rw [proof_den_observe, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_new]
    congr 1
    funext x
    rw [proof_den_swap]
  · obtain ⟨e, he⟩ := proof_safeRet_observe_inv (hf γ) t2
    exact Machine.agreeNom_new_comm_observe hE hI hW1 (hf γ) ((P.supp_fam γ).trans hD)
      (proof_supp_state_sub hqD) he

theorem proof_agreeAt_newCommNew (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
    AgreeAt (.new (.new r)) (.new (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨𝔸 × 𝔸, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), I.ofName p.2) : I.env (.base I.loc :: .base I.loc :: Γ)),
    ?_, ?_, proof_supports_two (proof_supports_new D) (proof_supports_new D),
    proof_supports_two' (proof_supports_new D) (proof_supports_new D),
    proof_funSupports_ccont₂ r γ I.ofName I.ofName (fun π x => I.ofName_smul π x)
      (fun π x => I.ofName_smul π x) hD,
    fun _ _ => Machine.agreeNom_new_comm_new hE hI hW1 (proof_supp_state_sub hqD)⟩
  · rw [proof_den_new, ← proof_bind_two]
    congr 1
  · rw [proof_den_new, ← proof_bind_two']
    congr 1
    funext y
    rw [proof_den_new]
    congr 1
    funext x
    rw [proof_den_swap]

theorem proof_safeRet_exhale_det {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRet I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    𝓟.Determinate := by
  obtain ⟨hnf, -⟩ := Machine.SafeD.proof_first_step (M := I.Mt) (k := .inr (.exhale A)) (v := 𝓟) hs
  exact Machine.only_mem (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) hnf

theorem proof_den_havoc (Q : Assn I Γ) (r : CTm T Γ l .reg) (γ : I.env Γ) :
    (CTm.havoc Q r).den γ =
      Tree.bind (Tree.thrF (I.havocT ((Q.wk (A := .unit)).fam γ))) fun _ => r.den γ := by
  unfold CTm.havoc Model.havocT
  rw [proof_den_exhale, Tree.thrF_bind, Tree.bind_assoc]
  congr 1
  funext a
  rw [proof_den_lam_apply, proof_den_inhale]
  have e : (Q.wk.wk.fam ((γ, a) : I.env (.unit :: Γ)) : Fam 𝔸 (I.ty .unit) W) = Q.wk.fam γ := rfl
  rw [e]
  congr 1
  funext b
  rw [proof_den_lam_apply, CTm.den_wk, CTm.den_wk]

theorem proof_havoc_two_eq (𝓠' 𝓠 : Fam 𝔸 (I.ty .unit) W) :
    (Tree.bind (I.exhale .unit 𝓠') fun _ => Tree.bind (I.inhale .unit 𝓠') fun _ => I.havocT 𝓠) =
      Tree.bind (I.havocT 𝓠') fun _ => I.havocT 𝓠 := by
  unfold Model.havocT
  rw [Tree.bind_assoc]

theorem proof_agreeAt_havocAbsorb (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAt (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  have sH' := (supports_havocT Q' γ).mono (Finset.coe_subset.2 hD)
  have sH := (supports_havocT Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty .unit, inferInstance,
    Tree.bind (I.exhale .unit ((Q'.wk (A := .unit)).fam γ)) fun _ =>
      Tree.bind (I.inhale .unit ((Q'.wk (A := .unit)).fam γ)) fun _ =>
        I.havocT ((Q.wk (A := .unit)).fam γ),
    I.havocT ((Q.wk (A := .unit)).fam γ), fun _ => r.den γ, ?_, proof_den_havoc Q r γ, ?_, sH,
    fun π hπ _ => hr π hπ, fun t1 _ => ?_⟩
  · rw [proof_havoc_two_eq, proof_den_havoc, proof_den_havoc, Tree.thrF_bind, Tree.bind_assoc]
  · rw [proof_havoc_two_eq]
    have h := Tree.supports_bind sH' (fun π hπ _ => sH π hπ :
      FunSupports (↑D : Set 𝔸) fun _ : I.ty .unit => I.havocT ((Q.wk (A := .unit)).fam γ))
    rwa [Set.union_self] at h
  · have hd' := proof_safeRet_exhale_det t1
    obtain ⟨e, p₀, w₀, hp, hj, -⟩ := proof_safeRet_exhale_inv hW1 hd' t1
    exact Machine.agreeNom_havoc_absorb hE hI hW1 hW2
      (𝓠' := (Q'.wk (A := .unit)).fam γ) (𝓠 := (Q.wk (A := .unit)).fam γ)
      (fun a p hp => ⟨a, hQQ γ hp⟩) hd' (hd γ) (((Q'.wk (A := .unit)).supp_fam γ).trans hD)
      (((Q.wk (A := .unit)).supp_fam γ).trans hD) (proof_supp_state_sub hqD)
      ⟨p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_agreeAt_inhaleExhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAt (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  have hfix : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) → π • γ = γ := fun π hπ =>
    smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha))
  have hQ : FunSupports (↑D : Set 𝔸)
      (fun y : I.ty A => (P.wk (A := .unit)).fam ((γ, y) : I.env (A :: Γ))) := by
    intro π hπ y
    rw [Assn.fam_smul]
    show (P.wk (A := .unit)).fam (π • γ, π • y) = _
    rw [hfix π hπ]
  have hk : FunSupports (↑D : Set 𝔸) (fun y : I.ty A =>
      Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam ((γ, y) : I.env (A :: Γ)))) fun _ =>
        (Tree.ret PUnit.unit : I.T PUnit)) := by
    intro π hπ y
    rw [Tree.smul_bind, I.smul_exhale, hQ π hπ y, Tree.smul_ret]
  refine ⟨PUnit, inferInstance,
    Tree.bind (I.inhale A (P.fam γ)) fun y =>
      Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam ((γ, y) : I.env (A :: Γ)))) fun _ =>
        Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [proof_den_inhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_exhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [proof_den_lam_apply, CTm.den_wk, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind ((supports_inhale P γ).mono (Finset.coe_subset.2 hD)) hk
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_inhale_exhale hW1 hW2 (𝓟 := P.fam γ)
      (𝓠 := fun y => (P.wk (A := .unit)).fam ((γ, y) : I.env (A :: Γ)))
      (fun y p hp => ⟨PUnit.unit, hp⟩) (fun y => hd (γ, y)) hQ (proof_supp_state_sub hqD)
      (supp_subset fun _ _ => rfl) fun g w _ => hav γ w

theorem proof_agreeAt_newInhaleExhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAt (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  have hfix : ∀ π : FinPerm 𝔸, (∀ a ∈ (↑D : Set 𝔸), π a = a) → π • γ = γ := fun π hπ =>
    smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_coe.2 (hD ha))
  have hP : FunSupports (↑D : Set 𝔸)
      (fun x : 𝔸 => P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ))) := by
    intro π hπ x
    rw [Assn.fam_smul]
    show P.fam (π • γ, π • I.ofName x) = P.fam (γ, I.ofName (π x))
    rw [hfix π hπ, I.ofName_smul]
  have hQ : FunSupports (↑D : Set 𝔸) (fun p : 𝔸 × I.ty A =>
      (P.wk (A := .unit)).fam (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ))) := by
    intro π hπ p
    rw [Assn.fam_smul]
    show (P.wk (A := .unit)).fam ((π • γ, π • I.ofName p.1), π • p.2) =
      (P.wk (A := .unit)).fam ((γ, I.ofName (π p.1)), π • p.2)
    rw [hfix π hπ, I.ofName_smul]
  have hK : FunSupports (↑D : Set 𝔸) (fun x : 𝔸 =>
      Tree.bind (I.inhale A (P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam
          (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ)))) fun _ =>
          (Tree.ret PUnit.unit : I.T PUnit)) := by
    intro π hπ x
    rw [Tree.smul_bind, I.smul_inhale, hP π hπ x]
    congr 1
    funext y
    rw [Tree.smul_bind, I.smul_exhale]
    have h2 := hQ π hπ (x, π⁻¹ • y)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_inv_smul] at h2
    rw [h2, Tree.smul_ret]
  refine ⟨PUnit, inferInstance,
    Tree.bind I.new fun x =>
      Tree.bind (I.inhale A (P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))) fun y =>
        Tree.bind (I.exhale .unit ((P.wk (A := .unit)).fam
          (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ)))) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [proof_den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [proof_den_inhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext y
    rw [proof_den_lam_apply, proof_den_exhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [proof_den_lam_apply, CTm.den_wk, CTm.den_wk, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (proof_supports_new D) hK
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_new_inhale_exhale hW1 hW2
      (𝓟 := fun x => P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))
      (𝓠 := fun x y => (P.wk (A := .unit)).fam
        (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ)))
      (fun x y p hp => ⟨PUnit.unit, hp⟩) (fun x y => hd ((γ, I.ofName x), y)) hP hQ
      (proof_supp_state_sub hqD) (supp_subset fun _ _ => rfl)
      fun x hx g w _ hxw => hav γ w x (fun h => hx (hD h)) hxw

theorem proof_agreeAt_newInhale (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) :
    AgreeAt (.new r) (.inhale (.base I.loc) Assn.emp r) P := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty (.base I.loc), inferInstance, Tree.bind I.new fun x => Tree.ret (I.ofName x),
    I.inhale (.base I.loc) ((Assn.emp : Assn I (.base I.loc :: Γ)).fam γ), (CTm.lam r).den γ,
    ?_, proof_den_inhale _ r γ, ?_,
    (supports_inhale (Assn.emp : Assn I (.base I.loc :: Γ)) γ).mono (Finset.coe_subset.2 hD),
    proof_funSupports_lam r γ hD, fun _ _ => ?_⟩
  · rw [proof_den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.thrF_ret, Tree.ret_bind, proof_den_lam_apply]
  · have h := Tree.supports_bind (proof_supports_new D)
      (fun π _ x => by
        rw [Tree.smul_ret, ← I.ofName_smul]
        rfl : FunSupports (↑D : Set 𝔸) fun x : 𝔸 => (Tree.ret (I.ofName x) : I.T _))
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_new_inhale (M₀ := I.mach) (El := TyDen I.base)
      (s := .base I.loc) hW1 (ι := I.ofName) (fun π x => (I.ofName_smul π x).symm)
      hsurj (𝓔 := (Assn.emp : Assn I (.base I.loc :: Γ)).fam γ) (fun _ => rfl) D q.1.1

end Ref

end SSA
