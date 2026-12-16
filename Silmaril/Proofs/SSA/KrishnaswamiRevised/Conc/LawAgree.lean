module

public import Silmaril.SSA.KrishnaswamiRevised.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/LawAgree.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem SafeDRev.proof_first_step {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {k : S.Kind} {v : S.Arg k} {κ : S.Ret k → Tree S.R X}
    {D : Finset 𝔸} {p : Part 𝔸 W Fml}
    (hs : M.SafeDRev sem Q Sp D (Tree.thrF (Tree.bind (Tree.op (R := S.R) ⟨k, v⟩) κ)) p) :
    M.step ⟨k, v⟩ p.1 ≠ none ∧ ∀ B b w', M.ActStep ⟨k, v⟩ p.1 B b w' → Disjoint B D →
      M.SafeDRev sem Q Sp (D ∪ supp p.1 ∪ supp (b, w')) (Tree.thrF (κ b)) (w', p.2) := by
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

theorem proof_agreeAt_observeRev (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hf : ∀ γ, (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    AgreeAtRev (.observe A P r) (r.subst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ), (CTm.lam r).den γ,
    den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I) e γ).trans hD), funSupports_lam r γ hD,
    fun _ _ => ?_⟩
  · rw [CTm.den_subst₁, Tree.thrF_ret, Tree.ret_bind]
    rfl
  · exact Machine.agreeNom_observe hW1 (hf γ) (state_mem_star (P := P.subst e) (hR γ hq)) D

theorem proof_agreeAt_exhaleWeakenRev (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P P' : Assn I (A :: Γ)}
    {F : CAssn T Γ} (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) l .reg) (hPP' : P.Entails P')
    (hd' : ∀ γ, (P'.fam γ).Determinate) :
    AgreeAtRev (.exhale A P' r) (.exhale A P r) ((liftA T (P.subst e)).star F) := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty A, inferInstance, I.exhale A (P'.fam γ), I.exhale A (P.fam γ), (CTm.lam r).den γ,
    den_exhale P' r γ, den_exhale P r γ,
    (supports_exhale P' γ).mono (Finset.coe_subset.2 hD),
    (supports_exhale P γ).mono (Finset.coe_subset.2 hD), funSupports_lam r γ hD,
    fun _ _ => ?_⟩
  exact Machine.agreeNom_exhale_weaken hW1 (fun a => hPP' (γ, a)) (hd' γ) (e := I.val e γ)
    (state_mem_star (P := P.subst e) hq) ((P.supp_fam γ).trans hD) ((P'.supp_fam γ).trans hD)

theorem proof_agreeAt_newDiscardRev (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T Γ l .reg) : AgreeAtRev (.new r.wk) r P := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind I.new fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun _ _ => ?_⟩
  · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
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

theorem proof_safeRet_exhale_invRev (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W}
    (hd : 𝓟.Determinate) {X : Type} [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸}
    {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    ∃ (e : I.ty A) (p₀ w₀ : W), p₀ ∈ 𝓟.sat e ∧ Join w₀ p₀ p.1 ∧
      Pool.SafeRetRev I.Mt T.sem (D ∪ supp p.1 ∪ supp (e, w₀)) (Tree.thrF (κ e)) (w₀, p.2) := by
  obtain ⟨hnf, hst⟩ := Machine.SafeDRev.proof_first_step (M := I.Mt) (k := .inr (.exhale A)) (v := 𝓟) hs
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

theorem proof_safeRet_observe_invRev {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional) {X : Type}
    [Nominal 𝔸 X] {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.observe A 𝓟) κ)) p) :
    ∃ e : I.ty A, p.1 ∈ SepAlg.star (𝓟.sat e) Set.univ := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.proof_first_step (M := I.Mt) (k := .inr (.observe A)) (v := 𝓟) hs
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

theorem proof_safeRet_act_invRev {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty (S.etrg f) → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.act f a) κ)) p) :
    I.mach.step ⟨f, a⟩ p.1 ≠ none := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.proof_first_step (M := I.Mt) (k := .inl f) (v := a) hs
  have e := Machine.only_step_of (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (a := ActSig.Act.mk (S := I.sig) (.inl f) a) trivial p.1
  exact fun h1 => hnf (e.trans h1)

theorem proof_agreeAt_inhaleInhaleRev (hI : I.mach.NoInvent) (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg) :
    AgreeAtRev (.inhale A P (.inhale B (Q.ren Ren.wk.lift) r))
      (.inhale B Q (.inhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_inhale P γ).mono (Finset.coe_subset.2 hD)
  have sQ := (supports_inhale Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty A × I.ty B, inferInstance, _, _,
    fun p => r.den (((γ, p.1), p.2) : I.env (B :: A :: Γ)), ?_, ?_, supports_two sP sQ,
    supports_two' sP sQ, funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD,
    fun _ _ => Machine.agreeNom_inhale_inhale hI hW1 ((P.supp_fam γ).trans hD)
      ((Q.supp_fam γ).trans hD) (supp_state_sub hqD)⟩
  · rw [den_inhale, ← bind_two]
    congr 1
    funext x
    rw [den_lam_apply, den_inhale, fam_wk]
    rfl
  · rw [den_inhale, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_inhale, fam_wk]
    congr 1
    funext x
    rw [den_lam_apply, den_swap]

theorem proof_agreeAt_exhaleExhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A B : S.Ty} {P : Assn I (A :: Γ)}
    {Q : Assn I (B :: Γ)} {R : CAssn T Γ} (r : CTm T (B :: A :: Γ) l .reg)
    (hdP : ∀ γ, (P.fam γ).Determinate) (hdQ : ∀ γ, (Q.fam γ).Determinate) :
    AgreeAtRev (.exhale A P (.exhale B (Q.ren Ren.wk.lift) r))
      (.exhale B Q (.exhale A (P.ren Ren.wk.lift) (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_exhale P γ).mono (Finset.coe_subset.2 hD)
  have sQ := (supports_exhale Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty A × I.ty B, inferInstance, _, _,
    fun p => r.den (((γ, p.1), p.2) : I.env (B :: A :: Γ)), ?_, ?_, supports_two sP sQ,
    supports_two' sP sQ, funSupports_ccont₂ r γ id id (fun _ _ => rfl) (fun _ _ => rfl) hD,
    fun t1 _ => ?_⟩
  · rw [den_exhale, ← bind_two]
    congr 1
    funext x
    rw [den_lam_apply, den_exhale, fam_wk]
    rfl
  · rw [den_exhale, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_exhale, fam_wk]
    congr 1
    funext x
    rw [den_lam_apply, den_swap]
  · obtain ⟨e, p₀, w₀, hp, hj, t1'⟩ := proof_safeRet_exhale_invRev hW1 (hdP γ) t1
    obtain ⟨e', p₁, w₁, hp', hj', -⟩ := proof_safeRet_exhale_invRev hW1 (hdQ γ) t1'
    exact Machine.agreeNom_exhale_exhale hE hI hW1 (hdP γ) (hdQ γ) ((P.supp_fam γ).trans hD)
      ((Q.supp_fam γ).trans hD) (supp_state_sub hqD)
      ⟨p₀, w₀, hp, ⟨p₁, w₁, hp', trivial, join_comm hj'⟩, join_comm hj⟩

theorem proof_agreeAt_newCommOpRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hL : ∀ a, I.mach.LocalAct a)
    {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {R : CAssn T Γ} (r : CTm T (S.etrg f :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.op f v.wk r)) (.op f v (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sA := (supports_act (I := I) v γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty (S.etrg f), inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (S.etrg f :: .base I.loc :: Γ)), ?_, ?_,
    supports_two (supports_new D) sA, supports_two' (supports_new D) sA,
    funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [den_new, ← bind_two]
    congr 1
    funext x
    rw [den_op, val_wk']
    rfl
  · rw [den_op, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_new]
    congr 1
    funext x
    rw [den_swap]
  · refine Machine.agreeNom_new_comm_act hE hI hW1 (hL _) ?_ (supp_state_sub hqD)
      (proof_safeRet_act_invRev t2)
    rw [ActSig.supp_act]
    exact (supp_val (I := I) v γ).trans hD

theorem proof_agreeAt_newCommInhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.inhale A (P.ren Ren.wk.lift) r)) (.inhale A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_inhale P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    supports_two (supports_new D) sP, supports_two' (supports_new D) sP,
    funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ _ => Machine.agreeNom_new_comm_inhale hE hI hW1 ((P.supp_fam γ).trans hD)
      (supp_state_sub hqD)⟩
  · rw [den_new, ← bind_two]
    congr 1
    funext x
    rw [den_inhale, fam_wk]
    rfl
  · rw [den_inhale, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_new]
    congr 1
    funext x
    rw [den_swap]

theorem proof_agreeAt_newCommExhaleRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hd : ∀ γ, (P.fam γ).Determinate) :
    AgreeAtRev (.new (.exhale A (P.ren Ren.wk.lift) r)) (.exhale A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_exhale P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    supports_two (supports_new D) sP, supports_two' (supports_new D) sP,
    funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [den_new, ← bind_two]
    congr 1
    funext x
    rw [den_exhale, fam_wk]
    rfl
  · rw [den_exhale, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_new]
    congr 1
    funext x
    rw [den_swap]
  · obtain ⟨e, p₀, w₀, hp, hj, -⟩ := proof_safeRet_exhale_invRev hW1 (hd γ) t2
    exact Machine.agreeNom_new_comm_exhale hE hI hW1 (hd γ) ((P.supp_fam γ).trans hD)
      (supp_state_sub hqD) ⟨p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_agreeAt_newCommObserveRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I (A :: Γ)}
    {R : CAssn T Γ} (r : CTm T (A :: .base I.loc :: Γ) l .reg)
    (hf : ∀ γ, (P.fam γ).Functional) :
    AgreeAtRev (.new (.observe A (P.ren Ren.wk.lift) r))
      (.observe A P (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  have sP := (supports_observe P γ).mono (Finset.coe_subset.2 hD)
  refine ⟨𝔸 × I.ty A, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), p.2) : I.env (A :: .base I.loc :: Γ)), ?_, ?_,
    supports_two (supports_new D) sP, supports_two' (supports_new D) sP,
    funSupports_ccont₂ r γ I.ofName id (fun π x => I.ofName_smul π x) (fun _ _ => rfl) hD,
    fun _ t2 => ?_⟩
  · rw [den_new, ← bind_two]
    congr 1
    funext x
    rw [den_observe, fam_wk]
    rfl
  · rw [den_observe, ← bind_two']
    congr 1
    funext y
    rw [den_lam_apply, den_new]
    congr 1
    funext x
    rw [den_swap]
  · obtain ⟨e, he⟩ := proof_safeRet_observe_invRev (hf γ) t2
    exact Machine.agreeNom_new_comm_observe hE hI hW1 (hf γ) ((P.supp_fam γ).trans hD)
      (supp_state_sub hqD) he

theorem proof_agreeAt_newCommNewRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {R : CAssn T Γ}
    (r : CTm T (.base I.loc :: .base I.loc :: Γ) l .reg) :
    AgreeAtRev (.new (.new r)) (.new (.new (r.ren Ren.swap))) R := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨𝔸 × 𝔸, inferInstance, _, _,
    fun p => r.den (((γ, I.ofName p.1), I.ofName p.2) : I.env (.base I.loc :: .base I.loc :: Γ)),
    ?_, ?_, supports_two (supports_new D) (supports_new D),
    supports_two' (supports_new D) (supports_new D),
    funSupports_ccont₂ r γ I.ofName I.ofName (fun π x => I.ofName_smul π x)
      (fun π x => I.ofName_smul π x) hD,
    fun _ _ => Machine.agreeNom_new_comm_new hE hI hW1 (supp_state_sub hqD)⟩
  · rw [den_new, ← bind_two]
    congr 1
  · rw [den_new, ← bind_two']
    congr 1
    funext y
    rw [den_new]
    congr 1
    funext x
    rw [den_swap]

theorem proof_safeRet_exhale_detRev {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type} [Nominal 𝔸 X]
    {κ : I.ty A → I.T X} {D : Finset 𝔸} {p : Part 𝔸 W T.Fml}
    (hs : Pool.SafeRetRev I.Mt T.sem D (Tree.thrF (Tree.bind (I.exhale A 𝓟) κ)) p) :
    𝓟.Determinate := by
  obtain ⟨hnf, -⟩ := Machine.SafeDRev.proof_first_step (M := I.Mt) (k := .inr (.exhale A)) (v := 𝓟) hs
  exact Machine.only_mem (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStep 𝔸 (actSigOf S I.base) (TyDen I.base) W) hnf

theorem proof_agreeAt_havocAbsorbRev (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {Q Q' : Assn I Γ}
    {R : CAssn T Γ} (r : CTm T Γ l .reg) (hQQ : Q'.Entails Q)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    AgreeAtRev (CTm.havoc Q' (CTm.havoc Q r)) (CTm.havoc Q r) R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  have sH' := (supports_havocT Q' γ).mono (Finset.coe_subset.2 hD)
  have sH := (supports_havocT Q γ).mono (Finset.coe_subset.2 hD)
  refine ⟨I.ty .unit, inferInstance,
    Tree.bind (I.exhale .unit ((Q'.wk (A := .unit)).fam γ)) fun _ =>
      Tree.bind (I.inhale .unit ((Q'.wk (A := .unit)).fam γ)) fun _ =>
        I.havocT ((Q.wk (A := .unit)).fam γ),
    I.havocT ((Q.wk (A := .unit)).fam γ), fun _ => r.den γ, ?_, den_havoc Q r γ, ?_, sH,
    fun π hπ _ => hr π hπ, fun t1 _ => ?_⟩
  · rw [havoc_two_eq, den_havoc, den_havoc, Tree.thrF_bind, Tree.bind_assoc]
  · rw [havoc_two_eq]
    have h := Tree.supports_bind sH' (fun π hπ _ => sH π hπ :
      FunSupports (↑D : Set 𝔸) fun _ : I.ty .unit => I.havocT ((Q.wk (A := .unit)).fam γ))
    rwa [Set.union_self] at h
  · have hd' := proof_safeRet_exhale_detRev t1
    obtain ⟨e, p₀, w₀, hp, hj, -⟩ := proof_safeRet_exhale_invRev hW1 hd' t1
    exact Machine.agreeNom_havoc_absorb hE hI hW1 hW2
      (𝓠' := (Q'.wk (A := .unit)).fam γ) (𝓠 := (Q.wk (A := .unit)).fam γ)
      (fun a p hp => ⟨a, hQQ γ hp⟩) hd' (hd γ) (((Q'.wk (A := .unit)).supp_fam γ).trans hD)
      (((Q.wk (A := .unit)).supp_fam γ).trans hD) (supp_state_sub hqD)
      ⟨p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_agreeAt_inhaleExhaleRev (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.Avail)
    (hd : ∀ δ : I.env (A :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAtRev (.inhale A P (.exhale .unit P.wk r.wk.wk)) r F := by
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
  · rw [den_inhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext y
    rw [den_lam_apply, den_exhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [den_lam_apply, CTm.den_wk, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind ((supports_inhale P γ).mono (Finset.coe_subset.2 hD)) hk
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_inhale_exhale hW1 hW2 (𝓟 := P.fam γ)
      (𝓠 := fun y => (P.wk (A := .unit)).fam ((γ, y) : I.env (A :: Γ)))
      (fun y p hp => ⟨PUnit.unit, hp⟩) (fun y => hd (γ, y)) hQ (supp_state_sub hqD)
      (supp_subset fun _ _ => rfl) fun g w _ => hav γ w

theorem proof_agreeAt_newInhaleExhaleRev (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {A : S.Ty}
    {P : Assn I (A :: .base I.loc :: Γ)} {F : CAssn T Γ} (r : CTm T Γ l .reg) (hav : P.AvailNu)
    (hd : ∀ δ : I.env (A :: .base I.loc :: Γ), ((P.wk (A := .unit)).fam δ).Determinate) :
    AgreeAtRev (.new (.inhale A P (.exhale .unit P.wk r.wk.wk.wk))) r F := by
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
  · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [den_inhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext y
    rw [den_lam_apply, den_exhale, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext b
    rw [den_lam_apply, CTm.den_wk, CTm.den_wk, CTm.den_wk, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (supports_new D) hK
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_new_inhale_exhale hW1 hW2
      (𝓟 := fun x => P.fam ((γ, I.ofName x) : I.env (.base I.loc :: Γ)))
      (𝓠 := fun x y => (P.wk (A := .unit)).fam
        (((γ, I.ofName x), y) : I.env (A :: .base I.loc :: Γ)))
      (fun x y p hp => ⟨PUnit.unit, hp⟩) (fun x y => hd ((γ, I.ofName x), y)) hP hQ
      (supp_state_sub hqD) (supp_subset fun _ _ => rfl)
      fun x hx g w _ hxw => hav γ w x (fun h => hx (hD h)) hxw

theorem proof_agreeAt_newInhaleRev (hW1 : NomSepAlg.W1 𝔸 W)
    {P : CAssn T Γ} (r : CTm T (.base I.loc :: Γ) l .reg)
    (hsurj : Function.Surjective I.ofName) :
    AgreeAtRev (.new r) (.inhale (.base I.loc) Assn.emp r) P := by
  refine fun γ q hq D hD hqD => ?_
  refine ⟨I.ty (.base I.loc), inferInstance, Tree.bind I.new fun x => Tree.ret (I.ofName x),
    I.inhale (.base I.loc) ((Assn.emp : Assn I (.base I.loc :: Γ)).fam γ), (CTm.lam r).den γ,
    ?_, den_inhale _ r γ, ?_,
    (supports_inhale (Assn.emp : Assn I (.base I.loc :: Γ)) γ).mono (Finset.coe_subset.2 hD),
    funSupports_lam r γ hD, fun _ _ => ?_⟩
  · rw [den_new, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [Tree.thrF_ret, Tree.ret_bind, den_lam_apply]
  · have h := Tree.supports_bind (supports_new D)
      (fun π _ x => by
        rw [Tree.smul_ret, ← I.ofName_smul]
        rfl : FunSupports (↑D : Set 𝔸) fun x : 𝔸 => (Tree.ret (I.ofName x) : I.T _))
    rwa [Set.union_self] at h
  · exact Machine.agreeNom_new_inhale (M₀ := I.mach) (El := TyDen I.base)
      (s := .base I.loc) hW1 (ι := I.ofName) (fun π x => (I.ofName_smul π x).symm)
      hsurj (𝓔 := (Assn.emp : Assn I (.base I.loc :: Γ)).fam γ) (fun _ => rfl) D q.1.1

end Ref

end SSA
