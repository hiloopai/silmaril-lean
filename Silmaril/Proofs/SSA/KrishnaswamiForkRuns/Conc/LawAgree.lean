module

public import Silmaril.SSA.KrishnaswamiForkRuns.Conc.LawAgree.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/LawAgree.lean
   Revision e04d168ec2635047a28e811ac3a9ae083c458cab. See NOTICES/KrishnaswamiSSA/README.md. -/

public section

namespace SSA.Machine

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [Nominal 𝔸 X]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_faultsNow_op_bind {a : S.Act} {κ : S.R a → Tree S.R X} {w : W} :
    M.FaultsNow (Tree.bind (Tree.op a) κ) w ↔ M.step a w = none := by
  have e : Tree.bind (Tree.op (R := S.R) a) κ = Tree.node a κ := by
    rw [Tree.op, Tree.bind_node]
    congr 1
    funext r
    rw [Tree.ret_bind]
  rw [e]
  refine ⟨?_, fun h => ⟨a, κ, rfl, h⟩⟩
  rintro ⟨a', κ', e', hn⟩
  cases Tree.node_act_inj e'
  exact hn

end SSA.Machine

namespace SSA.V4b3f8f5b.Ref

open _root_.SSA.Ref (TyDen actSigOf)
open _root_.SSA.Designated _root_.SSA.Designated.Ref _root_.SSA.Designated.SC
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

theorem proof_agreeAtRuns_observe (hW1 : NomSepAlg.W1 𝔸 W)
    {A : S.Ty} {P : Assn I.toInterpretation (A :: Γ)} {R : CAssn T Γ}
    (e : Tm S .pure Γ A) (r : CTm T (A :: Γ) ξ.g l .reg)
    (hf : ∀ γ, (R.sat γ).Nonempty → (P.fam γ).Functional)
    (hR : R.Entails ((liftA T (P.subst e)).star .top)) :
    SSA.SC.AgreeAtRuns (.observe A P r) (r.gsubst₁ e) R := by
  refine fun γ q hq D hD hqD => ?_
  have hne : ((R).sat γ).Nonempty := ⟨q, hq⟩
  refine ⟨I.ty A, inferInstance, I.observe A (P.fam γ), Tree.ret (I.val e γ),
    fun a => r.den (γ, a),
    den_observe P r γ, ?_, (supports_observe P γ).mono (Finset.coe_subset.2 hD),
    Machine.supports_ret_of_supp ((supp_val (I := I.toInterpretation) e γ).trans hD),
    (r.funSupports_body γ).mono (Finset.coe_subset.2 hD),
    fun _ _ => ?_⟩
  · rw [CTm.den_gsubst₁, Tree.thrF_ret, Tree.ret_bind]
  · exact Machine.agreeNom_observeD16 hW1 (hf γ hne) (state_mem_star (P := P.subst e) (hR γ hq)) D

theorem proof_not_faultsNow_observe_inv {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} (hf : 𝓟.Functional)
    {X : Type} {κ : I.ty A → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.observe A 𝓟) κ) h) :
    ∃ e : I.ty A, h ∈ SepAlg.star (𝓟.sat e) Set.univ := by
  have hnf : I.Mt.step ⟨.inr (.observe A), 𝓟⟩ h ≠ none :=
    fun h0 => hn (Machine.proof_faultsNow_op_bind.2 h0)
  have hne : observeSet 𝓟 h ≠ ∅ := fun h0 =>
    hnf ((Machine.withGhostT_step_observeD16 (M₀ := I.mach) hf h).trans (by
      rw [h0]
      unfold orFault
      split
      · rfl
      · exact absurd rfl ‹_›))
  obtain ⟨o, ho⟩ := Set.nonempty_iff_ne_empty.2 hne
  obtain ⟨e, w₀, p₀, hj, hp, -⟩ := ho
  exact ⟨e, p₀, w₀, hp, trivial, join_comm hj⟩

theorem proof_not_faultsNow_act_inv {f : S.EOp} {a : I.ty (S.esrc f)} {X : Type}
    {κ : I.ty (S.etrg f) → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.act f a) κ) h) : I.mach.step ⟨f, a⟩ h ≠ none := by
  have hnf : I.Mt.step ⟨.inl f, a⟩ h ≠ none := fun h0 => hn (Machine.proof_faultsNow_op_bind.2 h0)
  have e := Machine.only_step_of (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W)
    (a := ActSig.Act.mk (S := I.sig) (.inl f) a) trivial h
  exact fun h1 => hnf (e.trans h1)

theorem proof_not_faultsNow_observe_fun {A : S.Ty} {𝓟 : Fam 𝔸 (I.ty A) W} {X : Type}
    {κ : I.ty A → I.T X} {h : W}
    (hn : ¬ I.Mt.FaultsNow (Tree.bind (I.observe A 𝓟) κ) h) : 𝓟.Functional := by
  have hnf : I.Mt.step ⟨.inr (.observe A), 𝓟⟩ h ≠ none :=
    fun h0 => hn (Machine.proof_faultsNow_op_bind.2 h0)
  exact Machine.only_mem (M := I.mach.withGhost (TyDen I.base))
    (𝒜 := Machine.TStepD16 𝔸 (actSigOf S I.base) (TyDen I.base) W) hnf

theorem proof_agreeAtRuns_observeDiscard (hW1 : NomSepAlg.W1 𝔸 W) {A : S.Ty}
    (P : Assn I.toInterpretation (A :: Γ))
    {R : CAssn T Γ} (r : CTm T Γ ξ l .reg) : SSA.SC.AgreeAtRuns (.observe A P r.wkG) r R := by
  refine fun γ q hq D hD hqD => ?_
  have hr : Supports (↑D : Set 𝔸) (r.den γ) :=
    (CTm.supports_den r γ).mono (Finset.coe_subset.2 hD)
  refine ⟨PUnit, inferInstance, Tree.bind (I.observe A (P.fam γ)) fun _ => Tree.ret PUnit.unit,
    Tree.ret PUnit.unit, fun _ => r.den γ, ?_, ?_, ?_,
    Machine.supports_ret_of_supp (supp_subset fun _ _ => rfl), fun π hπ _ => hr π hπ,
    fun hn _ => ?_⟩
  · rw [den_observe, Tree.thrF_bind, Tree.bind_assoc]
    congr 1
    funext x
    rw [CTm.den_wkG, Tree.thrF_ret, Tree.ret_bind]
  · rw [Tree.thrF_ret, Tree.ret_bind]
  · have h := Tree.supports_bind (s := (↑D : Set 𝔸)) (t := (↑D : Set 𝔸))
      ((supports_observe P γ).mono (Finset.coe_subset.2 hD))
      (fun π _ _ => Tree.smul_ret π _ :
        FunSupports (↑D : Set 𝔸) fun _ : I.ty A => (Tree.ret PUnit.unit : I.T PUnit))
    rwa [Set.union_self] at h
  · have hf := proof_not_faultsNow_observe_fun hn
    obtain ⟨e, he⟩ := proof_not_faultsNow_observe_inv hf hn
    exact Machine.agreeNom_observe_discard hW1 hf he D

end SSA.V4b3f8f5b.Ref
