module

public import Silmaril.SSA.Krishnaswami.Trans.Fragments.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/Fragments.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe w v u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {V : Type u} [Category.{v} V] [CartesianMonoidalCategory V] [Distributive V]

attribute [-simp] MonoidalCategory.comp_whiskerRight MonoidalCategory.whisker_assoc
  MonoidalCategory.tensor_whiskerLeft MonoidalCategory.whiskerRight_tensor

attribute [local simp] comp_lift_assoc comp_toUnit comp_toUnit_assoc

open EEC (ofTy ofCtx ofLTy ofCTy)

namespace EEC

namespace Interp

variable {S : Sig} {M : ElgotModel V} (I : Interp S M)

section direct

variable {Γ : Ctx S} {A B : VTy S.Base}

theorem proof_interpC_iter_ret (s : Cmp S Γ none (.F A))
    (t : Cmp S Γ (some (.F A)) (.oplus (.F B) (.F A))) :
    I.interpC (Cmp.iter (S₁ := .ret A) (S₂ := .ret B) s t) =
      M.KD.bind (I.interpC s) (M.KD.iter
        (Model.toK (I.ret (.ret A)) (I.ret (.oplus (.ret B) (.ret A))) (I.interpC t))) := by
  have h := Model.toK₀_comp_it M.itD (I.ret (.ret A)) (I.ret (.ret B)) (I.interpC s)
    (I.interpC t)
  have e : ∀ {Γ' : V} {A' : VTy S.Base} (f : Γ' ⟶ M.hom M.I (M.cop (I.vt A') M.I)),
      Model.toK₀ (I.ret (.ret A')) f = f := fun f => Model.toK₀_free f
  rw [e, e] at h
  simp only [interpC]
  exact h

theorem proof_toK_iterBody (t : Cmp S (A :: Γ) none (.F (.sum B A))) :
    Model.toK (I.ret (.ret A)) (I.ret (.oplus (.ret B) (.ret A))) (I.interpC (Tm.iterBody t)) =
      I.interpC t := by
  -- the copower structures involved
  let cB := Model.Copow.free M.toModel M.I (I.vt B)
  let cA := Model.Copow.free M.toModel M.I (I.vt A)
  have hcZ : I.ret (.oplus (.ret B) (.ret A)) = cB.sum cA := rfl
  have hcA : I.ret (.ret A) = cA := rfl
  -- the two leaves `inl (F y)` and `inr (F x')` have Kleisli forms `⌈ιl y⌉` and `⌈ιr x'⌉`
  have hl : ∀ {Γ' : V}, Model.toK₀ (cB.sum cA)
      (M.comp (snd Γ' (I.vt B) ≫ M.inn _ M.I) (toUnit _ ≫ M.cinl _ _)) =
      M.Kd.pure (snd Γ' (I.vt B) ≫ Distributive.inl _ _) := by
    intro Γ'
    rw [Model.toK₀_comp cB (cB.sum cA), Model.toK₀_pure, Model.toK_inl, M.Kd.pure_bind_pure]
    simp
  have hr : ∀ {Γ' : V}, Model.toK₀ (cB.sum cA)
      (M.comp (snd Γ' (I.vt A) ≫ M.inn _ M.I) (toUnit _ ≫ M.cinr _ _)) =
      M.Kd.pure (snd Γ' (I.vt A) ≫ Distributive.inr _ _) := by
    intro Γ'
    rw [Model.toK₀_comp cA (cB.sum cA), Model.toK₀_pure, Model.toK_inr, M.Kd.pure_bind_pure]
    simp
  -- the case on `w` has Kleisli form `⌈π₂⌉`
  have hc : Model.toK₀ (cB.sum cA) (I.interpC (Cmp.case (.var .z)
      (.inl (Q := .F A) (.ret (.var (.z : Var (B :: .sum B A :: A :: Γ) B))))
      (.inr (P := .F B) (.ret (.var (.z : Var (A :: .sum B A :: A :: Γ) A)))))) =
      M.Kd.pure (snd _ _) := by
    simp only [interpC, interpV, var_z, M.id_comp]
    rw [Model.toK₀_reidx, Model.toK₀_case, hl, hr, M.Kd.case_pure, M.Kd.reidx_pure,
      Distributive.case_snd_inl_inr, lift_snd]
  have hs : I.interpC (Cmp.stoup : Cmp S Γ (some (.F A)) (.F A)) = toUnit _ ≫ M.id _ := by
    simp only [interpC]
  rw [hcZ, hcA, Tm.iterBody, interpC_letF', interpC_letF', hs, M.id_comp]
  rw [Model.toK_cocur, Model.toK₀_comp (Model.Copow.free M.toModel M.I _) (cB.sum cA),
    Model.toK_cocur, hc, Model.toK₀_free, M.Kd.bind_pure]

end direct

section directE

variable {ε : Eff} {Γ : SSA.Ctx S} {A B C : S.Ty}

theorem proof_interpC_E_var (x : SSA.Var Γ A) :
    I.interpC (Tm.var x : Tm S ε Γ A).E = M.KD.pure (I.var x.emb) := by
  rw [Tm.E_var, interpC_ret]; rfl

theorem proof_interpC_E_pop (p : S.POp) (a : Tm S ε Γ (S.psrc p)) :
    I.interpC (Tm.pop p a).E = M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ I.pop p)) := by
  rw [Tm.E_pop, interpC_letF, interpC_ret]; rfl

theorem proof_interpC_E_eop (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) :
    I.interpC (Tm.eop f a).E =
      M.KD.bind (I.interpC a.E) (M.KD.reidx (snd _ _) (I.eopD f)) := by
  rw [Tm.E_eop, interpC_letF]; rfl

theorem proof_interpC_E_let (a : Tm S ε Γ A) (b : Tm S ε (A :: Γ) B) :
    I.interpC (Tm.let_ a b).E = M.KD.bind (I.interpC a.E) (I.interpC b.E) := by
  rw [Tm.E_let, interpC_letF]

theorem proof_interpC_E_unit : I.interpC (Tm.unit : Tm S ε Γ .unit).E = M.KD.pure (toUnit _) := by
  rw [Tm.E_unit, interpC_ret]; rfl

theorem proof_interpC_E_pair (a : Tm S ε Γ A) (b : Tm S ε Γ B) :
    I.interpC (Tm.pair a b).E =
      M.KD.bind (I.interpC a.E) (M.KD.bind (M.KD.reidx (fst _ _) (I.interpC b.E))
        (M.KD.pure (lift (fst _ _ ≫ snd _ _) (snd _ _)))) := by
  rw [Tm.E_pair, interpC_letF, interpC_letF, interpC_ret, interpC_ren, ren_wk]; rfl

theorem proof_interpC_E_letpair (a : Tm S ε Γ (.prod A B)) (c : Tm S ε (B :: A :: Γ) C) :
    I.interpC (Tm.letpair a c).E =
      M.KD.bind (I.interpC a.E) (M.KD.reidx (SSA.Interp.unpair _ _ _) (I.interpC c.E)) := by
  rw [Tm.E_letpair, interpC_letF]
  refine congrArg _ ?_
  rw [M.KD_reidx]
  simp only [interpC, interpV, var_z, interpC_ren, ren_lift, ren_wk]
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ _) ?_
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp
  · simp

theorem proof_interpC_E_inl (a : Tm S ε Γ A) :
    I.interpC (Tm.inl (B := B) a).E =
      M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ Distributive.inl _ _)) := by
  rw [Tm.E_inl, interpC_letF, interpC_ret]; rfl

theorem proof_interpC_E_inr (a : Tm S ε Γ B) :
    I.interpC (Tm.inr (A := A) a).E =
      M.KD.bind (I.interpC a.E) (M.KD.pure (snd _ _ ≫ Distributive.inr _ _)) := by
  rw [Tm.E_inr, interpC_letF, interpC_ret]; rfl

theorem proof_interpC_E_case (a : Tm S ε Γ (.sum A B)) (b : Tm S ε (A :: Γ) C)
    (c : Tm S ε (B :: Γ) C) :
    I.interpC (Tm.case a b c).E =
      M.KD.bind (I.interpC a.E) (M.KD.case (I.interpC b.E) (I.interpC c.E)) := by
  rw [Tm.E_case, interpC_letF]
  refine congrArg _ ?_
  rw [M.KD_case]
  simp only [interpC, interpV, var_z, interpC_ren, ren_lift, ren_wk,
    Distributive.case_whiskerRight_comp]
  rw [← Category.assoc]
  have h : lift (𝟙 _) (snd (I.ctx (ofCtx Γ)) (I.vt (.sum (ofTy A) (ofTy B)))) ≫ fst _ _ ▷ _ =
      𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.id_comp]

theorem proof_interpC_E_abort (a : Tm S ε Γ .zero) :
    I.interpC (Tm.abort (A := A) a).E = M.KD.bind (I.interpC a.E) M.KD.abort := by
  rw [Tm.E_abort, interpC_letF]
  exact congrArg _ (Distributive.abort_ext _ _)

theorem proof_interpC_E_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    I.interpC (Tm.iter a b).E = M.KD.bind (I.interpC a.E) (M.KD.iter (I.interpC b.E)) := by
  rw [Tm.E_iter, proof_interpC_iter_ret, proof_toK_iterBody]

end directE

section values

variable (K : IndexedElgotFreyd.{w} V)
  (eop : (f : S.EOp) → K.Hom ((S.esrc f).interp I.base) ((S.etrg f).interp I.base))

theorem proof_var_emb_heq {Γ : SSA.Ctx S} {A : S.Ty} (x : SSA.Var Γ A) :
    HEq (I.var x.emb) ((I.toInterp K eop).var x) := by
  induction x with
  | z => exact HEqC.snd (I.ctx_ofCtx K eop _) (I.vt_ofTy K eop _)
  | s x ih =>
    exact HEqC.comp (HEqC.tensor_eq (I.ctx_ofCtx K eop _) (I.vt_ofTy K eop _))
      (I.ctx_ofCtx K eop _) (I.vt_ofTy K eop _)
      (HEqC.fst (I.ctx_ofCtx K eop _) (I.vt_ofTy K eop _)) ih

set_option hygiene false in
/-- Congruence for heterogeneous equality, with the object equations of this section. -/
local macro "heq_val" : tactic => `(tactic| repeat' first
  | assumption
  | exact EEC.Interp.vt_ofTy I K eop _
  | exact EEC.Interp.ctx_ofCtx I K eop _
  | exact EEC.Interp.toInterp_pop_heq I K eop _
  | exact EEC.Interp.proof_var_emb_heq I K eop _
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | apply HEqC.case
  | apply HEqC.abort
  | rfl)

theorem proof_interpV_toVal_heq : {Γ : SSA.Ctx S} → {A : S.Ty} → (v : Tm S .pure Γ A) →
    HEq (I.interpV v.toVal) ((I.toInterp K eop).interpP v)
  | _, _, .var x => by
    simp only [Tm.toVal_var, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .pop p v => by
    have ih := proof_interpV_toVal_heq v
    simp only [Tm.toVal_pop, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .let_ v w => by
    have ih₁ := proof_interpV_toVal_heq v
    have ih₂ := proof_interpV_toVal_heq w
    simp only [Tm.toVal_let, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .unit => by
    simp only [Tm.toVal_unit, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .pair v w => by
    have ih₁ := proof_interpV_toVal_heq v
    have ih₂ := proof_interpV_toVal_heq w
    simp only [Tm.toVal_pair, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .letpair v w => by
    have ih₁ := proof_interpV_toVal_heq v
    have ih₂ := proof_interpV_toVal_heq w
    simp only [Tm.toVal_letpair, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .inl v => by
    have ih := proof_interpV_toVal_heq v
    simp only [Tm.toVal_inl, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .inr v => by
    have ih := proof_interpV_toVal_heq v
    simp only [Tm.toVal_inr, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .case v w₁ w₂ => by
    have ih := proof_interpV_toVal_heq v
    have ih₁ := proof_interpV_toVal_heq w₁
    have ih₂ := proof_interpV_toVal_heq w₂
    simp only [Tm.toVal_case, interpV, SSA.Interp.interpP]; heq_val
  | _, _, .abort v => by
    have ih := proof_interpV_toVal_heq v
    simp only [Tm.toVal_abort, interpV, SSA.Interp.interpP]; heq_val

end values

section partA

theorem proof_ctx_toD (Γ : SSA.Ctx S) : I.ctx (ofCtx Γ) = I.toD.ctx Γ := I.ctx_ofCtx _ _ Γ

theorem proof_vt_toD (A : S.Ty) : I.vt (ofTy A) = I.toD.ty A := I.vt_ofTy _ _ A

theorem proof_toD_pop_heq (p : S.POp) : HEq (I.pop p) (I.toD.pop p) := I.toInterp_pop_heq _ _ p

theorem proof_var_toD {Γ : SSA.Ctx S} {A : S.Ty} (x : SSA.Var Γ A) : HEq (I.var x.emb) (I.toD.var x) :=
  I.proof_var_emb_heq _ _ x

/-- Congruence for heterogeneous equality between the semantics of EEC† and that of λ_iter. -/
local macro "heq_dir" : tactic => `(tactic| repeat' first
  | assumption
  | exact EEC.Interp.proof_vt_toD _ _
  | exact EEC.Interp.proof_ctx_toD _ _
  | exact EEC.Interp.proof_toD_pop_heq _ _
  | exact EEC.Interp.toD_eop_heq _ _
  | exact EEC.Interp.proof_var_toD _ _
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply IndexedFreyd.pure_heq
  | apply IndexedFreyd.reidx_heq
  | apply IndexedFreyd.bind_heq
  | apply IndexedFreyd.case_heq
  | apply IndexedFreyd.abort_heq
  | apply IndexedElgotFreyd.iter_heq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | rfl)

theorem proof_interpC_E {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (I.interpC a.E) (I.toD.interp a) := by
  induction a with
  | var x => rw [proof_interpC_E_var]; simp only [SSA.Interp.interp]; heq_dir
  | pop p a ih => rw [proof_interpC_E_pop]; simp only [SSA.Interp.interp]; heq_dir
  | eop f a ih => rw [proof_interpC_E_eop]; simp only [SSA.Interp.interp]; heq_dir
  | let_ a b iha ihb => rw [proof_interpC_E_let]; simp only [SSA.Interp.interp]; heq_dir
  | unit => rw [proof_interpC_E_unit]; simp only [SSA.Interp.interp]; heq_dir
  | pair a b iha ihb => rw [proof_interpC_E_pair]; simp only [SSA.Interp.interp]; heq_dir
  | letpair a c iha ihc => rw [proof_interpC_E_letpair]; simp only [SSA.Interp.interp]; heq_dir
  | inl a ih => rw [proof_interpC_E_inl]; simp only [SSA.Interp.interp]; heq_dir
  | inr a ih => rw [proof_interpC_E_inr]; simp only [SSA.Interp.interp]; heq_dir
  | case a b c iha ihb ihc => rw [proof_interpC_E_case]; simp only [SSA.Interp.interp]; heq_dir
  | abort a ih => rw [proof_interpC_E_abort]; simp only [SSA.Interp.interp]; heq_dir
  | iter a b iha ihb => rw [proof_interpC_E_iter]; simp only [SSA.Interp.interp]; heq_dir

theorem proof_toK₀_interpC_E {ε : Eff} {Γ : SSA.Ctx S} {A : S.Ty} (a : Tm S ε Γ A) :
    HEq (Model.toK₀ (I.ret (.ret (ofTy A))) (I.interpC a.E)) (I.toD.interp a) := by
  have e : Model.toK₀ (I.ret (.ret (ofTy A))) (I.interpC a.E) = I.interpC a.E :=
    Model.toK₀_free _
  rw [e]
  exact I.proof_interpC_E a

end partA

section label

variable {Γ : Ctx S} {A B : VTy S.Base}

variable (L L' N N₁ N₂ : LTy S.Base)

theorem proof_kl_stoup : I.kl L L (.stoup : Cmp S Γ (some L.toC) L.toC) = M.KL.pure (snd _ _) := by
  have h := Model.toK_id (M := M.toModel.dual) (I.lab L) (I.ctx Γ)
  simp only [kl, interpC]
  exact h

theorem proof_kl_fst (t : Cmp S Γ (some L.toC) (LTy.with_ N₁ N₂).toC) :
    I.kl L N₁ (.fst t) = M.KL.reidx (_ ◁ Distributive.inl _ _) (I.kl L (.with_ N₁ N₂) t) := by
  have h := Model.toK_inl_comp (M := M.toModel.dual) (I.lab N₁) (I.lab N₂) (I.lab L)
    (I.interpC t)
  simp only [kl, interpC]
  exact h

theorem proof_kl_snd (t : Cmp S Γ (some L.toC) (LTy.with_ N₁ N₂).toC) :
    I.kl L N₂ (.snd t) = M.KL.reidx (_ ◁ Distributive.inr _ _) (I.kl L (.with_ N₁ N₂) t) := by
  have h := Model.toK_inr_comp (M := M.toModel.dual) (I.lab N₁) (I.lab N₂) (I.lab L)
    (I.interpC t)
  simp only [kl, interpC]
  exact h

theorem proof_kl_pair (t : Cmp S Γ (some L.toC) N₁.toC) (s : Cmp S Γ (some L.toC) N₂.toC) :
    I.kl L (.with_ N₁ N₂) (.pair t s) = M.KL.case (I.kl L N₁ t) (I.kl L N₂ s) := by
  have h := Model.toK_copair (M := M.toModel.dual) (I.lab N₁) (I.lab N₂) (I.lab L)
    (I.interpC t) (I.interpC s)
  simp only [kl, interpC]
  exact h

theorem proof_kl_top : I.kl L .top (.top : Cmp S Γ (some L.toC) .top) = M.KL.abort :=
  Model.toK_zero (M := M.toModel.dual) (I.lab L) _

theorem proof_kl_lam (r : Cmp S (A :: Γ) (some L.toC) .ans) :
    I.kl L (.arr A) (.lam r) = I.kr L r := by
  have h := Model.toK_cocur (M := M.toModel.dual) (I.lab L) (I.interpC r)
  simp only [kl, kr, interpC]
  exact h

theorem proof_kl_fix (s : Cmp S Γ (some L.toC) L'.toC)
    (t : Cmp S Γ (some (.with_ L'.toC N.toC)) N.toC) :
    I.kl L N (.fix s t) =
      M.KL.bind (M.KL.iter (I.kl (.with_ L' N) N t))
        (M.KL.reidx (fst _ _ ▷ _) (I.kl L L' s)) := by
  have h := Model.toK_it_comp (M := M.toModel.dual) M.itL (I.lab N) (I.lab L') (I.lab L)
    (I.interpC t) (I.interpC s)
  simp only [kl, interpC]
  exact h

theorem proof_kl_slet (t : Cmp S Γ (some L.toC) L'.toC) (s : Cmp S Γ (some L'.toC) N.toC) :
    I.kl L N (.slet t s) =
      M.KL.bind (I.kl L' N s) (M.KL.reidx (fst _ _ ▷ _) (I.kl L L' t)) := by
  have h := Model.toK_comp (M := M.toModel.dual) (I.lab N) (I.lab L') (I.lab L) (I.interpC s)
    (I.interpC t)
  simp only [kl, interpC]
  exact h

theorem proof_kr_slet (t : Cmp S Γ (some L.toC) L'.toC) (r : Cmp S Γ (some L'.toC) .ans) :
    I.kr L (.slet t r) = M.KL.bind (I.kr L' r) (I.kl L L' t) := by
  have h := Model.toK₀_comp (M := M.toModel.dual) (I.lab L') (I.lab L) (I.interpC r)
    (I.interpC t)
  simp only [kl, kr, interpC]
  exact h

theorem proof_kr_app (t : Cmp S Γ (some L.toC) (LTy.arr A).toC) (v : Val S Γ A) :
    I.kr L (.app t v) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) (I.kl L (.arr A) t) := by
  have h := Model.toK₀_inn_comp (M := M.toModel.dual) (I.lab L) (I.interpV v) (I.interpC t)
  simp only [kl, kr, interpC]
  exact h

theorem proof_kr_opl (f : S.EOp) (v : Val S Γ (ofTy (S.esrc f)))
    (r : Cmp S (ofTy (S.etrg f) :: Γ) (some L.toC) .ans) :
    I.kr L (.opl f v (.lam r)) =
      M.KL.bind (M.KL.reidx (I.interpV v) (I.eopL f)) (I.kr L r) := by
  have h := Model.toK₀_comp_cocur (M := M.toModel.dual) (I.lab L) (I.interpV v ≫ I.eopL f)
    (I.interpC r)
  simp only [kr, interpC]
  exact h

theorem proof_kr_let (v : Val S Γ A) (r : Cmp S (A :: Γ) (some L.toC) .ans) :
    I.kr L (.let_ v r) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) (I.kr L r) := by
  have h := Model.toK₀_reidx (M := M.toModel.dual) (I.lab L) (lift (𝟙 _) (I.interpV v))
    (I.interpC r)
  simp only [kr, interpC]
  exact h

theorem proof_kr_letpair (v : Val S Γ (.prod A B)) (r : Cmp S (B :: A :: Γ) (some L.toC) .ans) :
    I.kr L (.letpair v r) =
      M.KL.reidx (lift (𝟙 _) (I.interpV v) ≫ SSA.Interp.unpair _ _ _) (I.kr L r) := by
  have h := Model.toK₀_reidx (M := M.toModel.dual) (I.lab L)
    (lift (𝟙 _) (I.interpV v) ≫ SSA.Interp.unpair _ _ _) (I.interpC r)
  simp only [kr, interpC]
  rw [← Category.assoc]
  exact h

theorem proof_kr_case (v : Val S Γ (.sum A B)) (r₁ : Cmp S (A :: Γ) (some L.toC) .ans)
    (r₂ : Cmp S (B :: Γ) (some L.toC) .ans) :
    I.kr L (.case v r₁ r₂) =
      M.KL.reidx (lift (𝟙 _) (I.interpV v)) (M.KL.case (I.kr L r₁) (I.kr L r₂)) := by
  have h := Model.toK₀_lift_case (M := M.toModel.dual) (I.lab L) (I.interpV v) (I.interpC r₁)
    (I.interpC r₂)
  simp only [kr, interpC]
  exact h

theorem proof_kr_abort (v : Val S Γ .zero) :
    I.kr L (.abort v) = M.KL.reidx (lift (𝟙 _) (I.interpV v)) M.KL.abort := by
  have h := Model.toK₀_reidx (M := M.toModel.dual) (I.lab L) (lift (𝟙 _) (I.interpV v))
    (Distributive.abort : I.ctx Γ ⊗ 𝟘_ V ⟶ M.hom (I.ct L.toC) M.R)
  simp only [kr, interpC]
  exact h.trans (congrArg _ (Distributive.abort_ext _ _))

end label

section partB

theorem proof_ctx_toL (Γ : SSA.Ctx S) : I.ctx (ofCtx Γ) = I.toL.ctx Γ := I.ctx_ofCtx _ _ Γ

theorem proof_vt_toL (A : S.Ty) : I.vt (ofTy A) = I.toL.ty A := I.vt_ofTy _ _ A

theorem proof_car_toL (L : S.LTy) : I.vt (ofLTy L).car = I.toL.lty L := I.vt_car _ _ L

theorem proof_interpV_toL {Γ : SSA.Ctx S} {A : S.Ty} (v : Tm S .pure Γ A) :
    HEq (I.interpV v.toVal) (I.toL.interpP v) := I.proof_interpV_toVal_heq _ _ v

/-- Congruence for heterogeneous equality between the semantics of EEC† and that of λ_lab. -/
local macro "heq_lab" : tactic => `(tactic| repeat' first
  | assumption
  | exact EEC.Interp.proof_vt_toL _ _
  | exact EEC.Interp.proof_car_toL _ _
  | exact EEC.Interp.proof_ctx_toL _ _
  | exact EEC.Interp.toL_eop_heq _ _
  | exact EEC.Interp.proof_interpV_toL _ _
  | apply HEqC.tensor_eq
  | apply HEqC.sum_eq
  | apply IndexedFreyd.pure_heq
  | apply IndexedFreyd.reidx_heq
  | apply IndexedFreyd.bind_heq
  | apply IndexedFreyd.case_heq
  | apply IndexedFreyd.abort_heq
  | apply IndexedElgotFreyd.iter_heq
  | apply HEqC.comp
  | apply HEqC.lift
  | apply HEqC.whiskerRight
  | apply HEqC.whiskerLeft
  | apply HEqC.id
  | apply HEqC.toUnit
  | apply HEqC.fst
  | apply HEqC.snd
  | apply HEqC.inl
  | apply HEqC.inr
  | rfl)

theorem proof_kform_toCmp {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} (u : LTm S Γ L P) :
    HEq (I.kform L P u.toCmp) (I.toL.interpL u) := by
  induction u with
  | stoup => simp only [LTm.toCmp_stoup, kform, proof_kl_stoup, SSA.Interp.interpL]; heq_lab
  | fst t ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_fst, kform, proof_kl_fst, SSA.Interp.interpL]; heq_lab
  | snd t ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_snd, kform, proof_kl_snd, SSA.Interp.interpL]; heq_lab
  | pair t s iht ihs =>
    simp only [kform] at iht ihs
    simp only [LTm.toCmp_pair, kform, proof_kl_pair, SSA.Interp.interpL]; heq_lab
  | top => simp only [LTm.toCmp_top, kform, proof_kl_top, SSA.Interp.interpL]; heq_lab
  | lam r ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_lam, kform, proof_kl_lam, SSA.Interp.interpL]; exact ih
  | fix s t ihs iht =>
    simp only [kform] at ihs iht
    simp only [LTm.toCmp_fix, kform, proof_kl_fix, SSA.Interp.interpL]; heq_lab
  | app t v ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_app, kform, proof_kr_app, SSA.Interp.interpL]; heq_lab
  | let_ v r ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_let, kform, proof_kr_let, SSA.Interp.interpL]; heq_lab
  | op f v r ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_op, kform, proof_kr_opl, SSA.Interp.interpL]; heq_lab
  | letpair v r ih =>
    simp only [kform] at ih
    simp only [LTm.toCmp_letpair, kform, proof_kr_letpair, SSA.Interp.interpL]; heq_lab
  | case v r₁ r₂ ih₁ ih₂ =>
    simp only [kform] at ih₁ ih₂
    simp only [LTm.toCmp_case, kform, proof_kr_case, SSA.Interp.interpL]; heq_lab
  | abort v => simp only [LTm.toCmp_abort, kform, proof_kr_abort, SSA.Interp.interpL]; heq_lab
  | @slet Γ L N P t u iht ihu =>
    simp only [kform] at iht
    cases P with
    | lab N' =>
      simp only [kform] at ihu
      simp only [LTm.toCmp_slet, kform, proof_kl_slet, SSA.Interp.interpL, SSA.Interp.sbind]; heq_lab
    | reg =>
      simp only [kform] at ihu
      simp only [LTm.toCmp_slet, kform, proof_kr_slet, SSA.Interp.interpL, SSA.Interp.sbind]; heq_lab

theorem proof_kform_sound {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : LEqv u u') : I.kform L P u.toCmp = I.kform L P u'.toCmp :=
  eq_of_heq ((I.proof_kform_toCmp u).trans
    ((heq_of_eq (I.toL.sound_lab h)).trans (I.proof_kform_toCmp u').symm))

theorem proof_toCmp_sound {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P}
    (h : LEqv u u') : I.interpC u.toCmp = I.interpC u'.toCmp := by
  have hk := I.proof_kform_sound h
  cases P with
  | lab N =>
    exact Model.toK_injective (M := M.toModel.dual) (I.lab (ofLTy N)) (I.lab (ofLTy L)) hk
  | reg => exact Model.toK₀_injective (M := M.toModel.dual) (I.lab (ofLTy L)) hk

end partB

end Interp

end EEC

end SSA
