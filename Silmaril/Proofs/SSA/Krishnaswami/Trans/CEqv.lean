module

public import Silmaril.SSA.Krishnaswami.Trans.CSubst.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Eqv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Trans/CEqv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace LTm

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

theorem proof_case_wk₁_substTop {A' : S.Ty} (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L)
    (v : Tm S .pure (A' :: Γ) (.sum A B)) :
    (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).substTop v = .case v r₁.wk₁ r₂.wk₁ := by
  simp only [substTop, LTm.subst, wk₁_subst_lift_cons, subst_wk_lift, Tm.subst, Subst.cons,
    Tm.up_pure]

end LTm

namespace LEqv

variable {Γ Δ : Ctx S} {L : S.LTy} {P : S.CTy} {A B C : S.Ty}

open LTm

theorem proof_let_inl_case (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
    LEqv (.let_ (.inl (.var .z)) (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).wk₁) r₁ := by
  refine (LEqv.let_beta _ _).trans ?_
  rw [← substTop_eq, proof_case_wk₁_substTop]
  exact (LEqv.case_beta_l _ _ _).trans (.of_eq (wk₁_subst₁_var r₁))

theorem proof_let_inr_case (r₁ : Reg S (A :: Γ) L) (r₂ : Reg S (B :: Γ) L) :
    LEqv (.let_ (.inr (.var .z)) (LTm.case (.var .z) r₁.wk₁ r₂.wk₁).wk₁) r₂ := by
  refine (LEqv.let_beta _ _).trans ?_
  rw [← substTop_eq, proof_case_wk₁_substTop]
  exact (LEqv.case_beta_r _ _ _).trans (.of_eq (wk₁_subst₁_var r₂))

theorem proof_let_inl_jump :
    LEqv (.let_ (.inl (.var .z)) (jump : Reg S (.sum B A :: B :: Γ) _))
      (.app (.fst .stoup) (.var .z)) := by
  have h := proof_let_inl_case (L := .prod (.arr B) (.arr A)) (Γ := Γ)
    (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))
  simpa only [LTm.wk₁, LTm.ren, Tm.ren, Ren.lift] using h

theorem proof_let_inr_jump :
    LEqv (.let_ (.inr (.var .z)) (jump : Reg S (.sum B A :: A :: Γ) _))
      (.app (.snd .stoup) (.var .z)) := by
  have h := proof_let_inr_case (L := .prod (.arr B) (.arr A)) (Γ := Γ)
    (.app (.fst .stoup) (.var .z)) (.app (.snd .stoup) (.var .z))
  simpa only [LTm.wk₁, LTm.ren, Tm.ren, Ren.lift] using h

theorem proof_case_var_eta (r : Reg S (.sum A B :: Γ) L) :
    LEqv (.case (.var .z) (r.wk₁.subst₁ (.inl (.var .z))).wk₁ (r.wk₁.subst₁ (.inr (.var .z))).wk₁)
      r := by
  have h := LEqv.case_eta (.var .z) r.wk₁
  rw [wk₁_subst₁_var] at h
  refine LEqv.trans (.of_eq ?_) h
  simp only [LTm.substTop, LTm.subst₁, LTm.wk₁, LTm.subst_ren, LTm.ren_subst]
  congr 2 <;> subst_ext

theorem proof_let_pair_letpair (r : Reg S (B :: A :: Γ) L) :
    LEqv (.let_ (.pair (.var (.s .z)) (.var .z))
      ((LTm.letpair (.var .z) (r.ren Ren.wk.lift.lift)).ren (Ren.wk.comp Ren.wk).lift)) r := by
  refine (LEqv.let_beta _ _).trans ?_
  simp only [LTm.subst₁, LTm.ren, LTm.subst, Tm.ren, Tm.subst, Ren.lift, Subst.cons, Tm.up_pure]
  refine (LEqv.letpair_beta _ _ _).trans (.of_eq ?_)
  simp only [LTm.subst₂, LTm.subst_ren, LTm.subst_subst]
  refine Eq.trans (congrArg (fun σ => LTm.subst σ r) ?_) (subst_id r)
  subst_ext

theorem proof_letpair_let_pair (r : Reg S (.prod A B :: Γ) L) :
    LEqv (.letpair (.var .z) (.let_ (.pair (.var (.s .z)) (.var .z))
      (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift))) r := by
  have h := LEqv.letpair_eta (.var .z) r.wk₁
  rw [wk₁_subst₁_var] at h
  refine LEqv.trans (.letpair_congr (.refl _) ((LEqv.let_beta _ _).trans (.of_eq ?_))) h
  simp only [LTm.subst₁, LTm.wk₁, LTm.subst_ren]
  congr 1; subst_ext

end LEqv

namespace Tm

variable {Γ Γ' Δ Θ : Ctx S} {A A' B C D : S.Ty} {L : S.LTy} {ε : Eff}

open LTm

theorem proof_LoopBody_ssubst {L : S.LTy} (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (θ : Lbl S Δ L (.prod (.arr B) (.arr A))) :
    (LoopBody b ρ).ssubst θ
      = .lam (b.Cren ρ.lift (.case (.var .z) (.app (.fst θ.wk.wk.wk) (.var .z))
          (.app (.snd θ.wk.wk.wk) (.var .z)))) := by
  simp only [LoopBody, LTm.ssubst, Cren_ssubst]

theorem proof_LoopBody_ssubst_eqv {L : S.LTy} (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    {θ : Lbl S Δ L (.prod (.arr B) (.arr A))} {s : Lbl S Δ L (.arr B)} {t : Lbl S Δ L (.arr A)}
    (hs : LEqv (.fst θ) s) (ht : LEqv (.snd θ) t) :
    LEqv ((LoopBody b ρ).ssubst θ)
      (.lam (b.Cren ρ.lift (.case (.var .z) (.app s.wk.wk.wk (.var .z))
          (.app t.wk.wk.wk (.var .z))))) := by
  rw [proof_LoopBody_ssubst]
  have hs' : LEqv (.fst (θ.wk (B := A)).wk.wk) (s.wk.wk.wk (B := B)) :=
    ((hs.wk (B := A)).wk (B := .sum B A)).wk
  have ht' : LEqv (.snd (θ.wk (B := A)).wk.wk) (t.wk.wk.wk (B := A)) :=
    ((ht.wk (B := A)).wk (B := .sum B A)).wk
  exact .lam_congr (Cren_congr b _ (.case_congr (.refl _)
    (.app_congr hs' (.refl _)) (.app_congr ht' (.refl _))))

theorem proof_Loop_beta (b : Tm S ε (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L) :
    LEqv (Loop b ρ r)
      (.lam (b.Cren ρ.lift (.case (.var .z) r.wk₁.wk₁ (.app (Loop b ρ r).wk.wk.wk (.var .z))))) := by
  refine (LEqv.fix_beta _ _).trans ?_
  refine (proof_LoopBody_ssubst_eqv b ρ (LEqv.fst_pair _ _) (LEqv.snd_pair _ _)).trans ?_
  exact .lam_congr (Cren_congr b _ (.case_congr (.refl _) (LEqv.app_lam_wk r.wk₁.wk₁) (.refl _)))

theorem proof_Cren_let_eta (a : Tm S .imp Γ A) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    (Tm.let_ a (.var .z)).Cren ρ r = a.Cren ρ r := by
  cren_eq

theorem proof_Cren_let_beta (v : Tm S .pure Γ A) (b : Tm S .imp (A :: Γ) B) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.let_ v.up b).Cren ρ r) ((b.subst₁ v).Cren ρ r) :=
  (Cren_up_pure v ρ _).trans (Cren_lift_wk₁_subst₁ b v ρ r)

theorem proof_Cren_let_assoc (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) B) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.let_ (.let_ a b) c).Cren ρ r = (Tm.let_ a (.let_ b c.wk₁)).Cren ρ r := by
  cren_eq

theorem proof_Cren_pop_bind (p : S.POp) (a : Tm S .imp Γ (S.psrc p)) (ρ : Ren Γ Δ)
    (r : Reg S (S.ptrg p :: Δ) L) :
    (Tm.pop p a).Cren ρ r = (Tm.let_ a (.pop p (.var .z))).Cren ρ r := by
  cren_eq

theorem proof_Cren_eop_bind (f : S.EOp) (a : Tm S .imp Γ (S.esrc f)) (ρ : Ren Γ Δ)
    (r : Reg S (S.etrg f :: Δ) L) :
    (Tm.eop f a).Cren ρ r = (Tm.let_ a (.eop f (.var .z))).Cren ρ r := by
  cren_eq

theorem proof_Cren_pair_bind (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (ρ : Ren Γ Δ)
    (r : Reg S (.prod A B :: Δ) L) :
    (Tm.pair a b).Cren ρ r
      = (Tm.let_ a (.let_ b.wk (.pair (.var (.s .z)) (.var .z)))).Cren ρ r := by
  cren_eq

theorem proof_Cren_inl_bind (a : Tm S .imp Γ A) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    (Tm.inl a).Cren ρ r = (Tm.let_ a (.inl (.var .z))).Cren ρ r := by
  cren_eq

theorem proof_Cren_inr_bind (a : Tm S .imp Γ B) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    (Tm.inr a).Cren ρ r = (Tm.let_ a (.inr (.var .z))).Cren ρ r := by
  cren_eq

theorem proof_Cren_letpair_bind (a : Tm S .imp Γ (.prod A B)) (c : Tm S .imp (B :: A :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.letpair a c).Cren ρ r
      = (Tm.let_ a (.letpair (.var .z) (c.ren Ren.wk.lift.lift))).Cren ρ r := by
  cren_eq

theorem proof_Cren_case_bind (a : Tm S .imp Γ (.sum A B)) (b : Tm S .imp (A :: Γ) C)
    (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    (Tm.case a b c).Cren ρ r = (Tm.let_ a (.case (.var .z) b.wk₁ c.wk₁)).Cren ρ r := by
  cren_eq

theorem proof_Cren_abort_bind (a : Tm S .imp Γ .zero) (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L) :
    (Tm.abort a).Cren ρ r = (Tm.let_ a (.abort (.var .z))).Cren ρ r := by
  cren_eq

theorem proof_Cren_iter_bind (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    (Tm.iter a b).Cren ρ r = (Tm.let_ a (.iter (.var .z) b.wk₁)).Cren ρ r := by
  cren_eq

theorem proof_Cren_let_pair_assoc (a : Tm S .imp Γ (.prod A B)) (c : Tm S .imp (B :: A :: Γ) C)
    (d : Tm S .imp (C :: Γ) D) (ρ : Ren Γ Δ) (r : Reg S (D :: Δ) L) :
    (Tm.let_ (.letpair a c) d).Cren ρ r = (Tm.letpair a (.let_ c d.wk₁₂)).Cren ρ r := by
  cren_eq

theorem proof_Cren_init (a : Tm S .imp Γ .zero) (b b' : Tm S .imp (A :: Γ) B) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    (Tm.let_ (.abort a) b).Cren ρ r = (Tm.let_ (.abort a) b').Cren ρ r := by
  simp only [Tm.Cren]

theorem proof_Cren_unit_eta (v : Tm S .pure Γ .unit) (ρ : Ren Γ Δ) (r : Reg S (.unit :: Δ) L) :
    LEqv ((v.up (ε := .imp)).Cren ρ r) ((Tm.unit (ε := .imp)).Cren ρ r) :=
  (Cren_up_pure v ρ r).trans (LEqv.subst₁_congr r (VEqv.unit_eta _))

theorem proof_Cren_pair_beta (a : Tm S .imp Γ A) (b : Tm S .imp Γ B) (c : Tm S .imp (B :: A :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.letpair (.pair a b) c).Cren ρ r) ((Tm.let_ a (.let_ b.wk c)).Cren ρ r) := by
  have e : c.Cren (ρ.comp (Ren.wk (A := .prod A B))).lift.lift
      (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)
      = (c.Cren ρ.lift.lift r.wk₁.wk₁).ren Ren.wk.lift.lift := by cren_eq
  have e' : (Tm.let_ a (.let_ b.wk c)).Cren ρ r
      = a.Cren ρ (b.Cren (ρ.comp Ren.wk) (c.Cren ρ.lift.lift r.wk₁.wk₁)) := by cren_eq
  rw [e']
  simp only [Tm.Cren]
  rw [e]
  exact Cren_congr a ρ (Cren_congr b _ (LEqv.proof_let_pair_letpair _))

theorem proof_Cren_pair_eta (a : Tm S .imp Γ (.prod A B)) (ρ : Ren Γ Δ) (r : Reg S (.prod A B :: Δ) L) :
    LEqv ((Tm.letpair a (.pair (.var (.s .z)) (.var .z))).Cren ρ r) (a.Cren ρ r) := by
  have e : (Tm.pair (.var (.s .z)) (.var .z) : Tm S .imp (B :: A :: Γ) _).Cren
      (ρ.comp (Ren.wk (A := .prod A B))).lift.lift (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift)
      = .let_ (.pair (.var (.s .z)) (.var .z)) (r.ren ((Ren.wk.comp Ren.wk).comp Ren.wk).lift) := by
    cren_eq
  simp only [Tm.Cren] at e ⊢
  rw [e]
  exact Cren_congr a ρ (LEqv.proof_letpair_let_pair r)

theorem proof_Cren_case_beta_l (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case (.inl a) b c).Cren ρ r) ((Tm.let_ a b).Cren ρ r) :=
  (Cren_case' (.inl a) b c ρ r).trans (Cren_congr a ρ (LEqv.proof_let_inl_case _ _))

theorem proof_Cren_case_beta_r (a : Tm S .imp Γ B) (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C)
    (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.case (.inr a) b c).Cren ρ r) ((Tm.let_ a c).Cren ρ r) :=
  (Cren_case' (.inr a) b c ρ r).trans (Cren_congr a ρ (LEqv.proof_let_inr_case _ _))

theorem proof_Cren_inl_var (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: A :: Δ) L) :
    LEqv ((Tm.inl (.var .z) : Tm S .imp (A :: Γ) (.sum A B)).Cren ρ.lift r)
      (r.subst₁ (.inl (.var .z))) := by
  have h := Cren_up_pure (ε := .imp) (Tm.inl (.var .z) : Tm S .pure (A :: Γ) (.sum A B)) ρ.lift r
  simpa only [Tm.up, Tm.ren, Ren.lift_z] using h

theorem proof_Cren_inr_var (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: B :: Δ) L) :
    LEqv ((Tm.inr (.var .z) : Tm S .imp (B :: Γ) (.sum A B)).Cren ρ.lift r)
      (r.subst₁ (.inr (.var .z))) := by
  have h := Cren_up_pure (ε := .imp) (Tm.inr (.var .z) : Tm S .pure (B :: Γ) (.sum A B)) ρ.lift r
  simpa only [Tm.up, Tm.ren, Ren.lift_z] using h

theorem proof_Cren_case_eta (a : Tm S .imp Γ (.sum A B)) (ρ : Ren Γ Δ) (r : Reg S (.sum A B :: Δ) L) :
    LEqv ((Tm.case a (.inl (.var .z)) (.inr (.var .z))).Cren ρ r) (a.Cren ρ r) :=
  (Cren_case' a _ _ ρ r).trans (Cren_congr a ρ
    ((LEqv.case_congr (.refl _) (proof_Cren_inl_var ρ r.wk₁).wk₁ (proof_Cren_inr_var ρ r.wk₁).wk₁).trans
      (LEqv.proof_case_var_eta r)))

theorem proof_Cren_let_case (a : Tm S .imp Γ (.sum A B)) (b : Tm S .imp (A :: Γ) C)
    (c : Tm S .imp (B :: Γ) C) (d : Tm S .imp (C :: Γ) D) (ρ : Ren Γ Δ) (r : Reg S (D :: Δ) L) :
    LEqv ((Tm.let_ (.case a b c) d).Cren ρ r)
      ((Tm.case a (.let_ b d.wk₁) (.let_ c d.wk₁)).Cren ρ r) := by
  refine (Cren_case' a b c ρ _).trans (LEqv.trans (.of_eq ?_) (Cren_case' a _ _ ρ r).symm)
  cren_eq

theorem proof_Cren_inl_jump (c : Tm S .imp Γ B) (ρ : Ren Γ Δ) :
    LEqv ((Tm.inl (B := A) c).Cren ρ jump) (c.Cren ρ (.app (.fst .stoup) (.var .z))) := by
  simp only [Tm.Cren, LTm.wk₁, jump_ren_lift]
  exact Cren_congr c ρ LEqv.proof_let_inl_jump

theorem proof_Cren_inr_jump (c : Tm S .imp Γ A) (ρ : Ren Γ Δ) :
    LEqv ((Tm.inr (A := B) c).Cren ρ jump) (c.Cren ρ (.app (.snd .stoup) (.var .z))) := by
  simp only [Tm.Cren, LTm.wk₁, jump_ren_lift]
  exact Cren_congr c ρ LEqv.proof_let_inr_jump

theorem proof_Cren_inl_var_jump (ρ : Ren Γ Δ) :
    LEqv ((Tm.inl (B := A) (.var .z) : Tm S .imp (B :: Γ) _).Cren ρ.lift jump)
      (.app (.fst .stoup) (.var .z)) := by
  refine (proof_Cren_inl_jump _ _).trans (.of_eq ?_)
  cren_eq

theorem proof_Cren_inr_var_jump (ρ : Ren Γ Δ) :
    LEqv ((Tm.inr (A := B) (.var .z) : Tm S .imp (A :: Γ) _).Cren ρ.lift jump)
      (.app (.snd .stoup) (.var .z)) := by
  refine (proof_Cren_inr_jump _ _).trans (.of_eq ?_)
  cren_eq

theorem proof_Cren_iter_beta (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a b).Cren ρ r)
      ((Tm.let_ a (.case b (.var .z) (.iter (.var .z) b.wk₁₂))).Cren ρ r) := by
  rw [Cren_iter]
  have h₁ : LEqv (.app (Loop b ρ r).wk (.var .z))
      (b.Cren ρ.lift (.case (.var .z) r.wk₁.wk₁ (.app (Loop b ρ r).wk.wk.wk (.var .z)))) :=
    (LEqv.app_congr (proof_Loop_beta b ρ r).wk (.refl _)).trans (LEqv.app_lam_wk _)
  have h₂ : LEqv ((Tm.case b (.var .z) (.iter (.var .z) b.wk₁₂)).Cren ρ.lift r.wk₁)
      (b.Cren ρ.lift (.case (.var .z) r.wk₁.wk₁ (.app (Loop b ρ r).wk.wk.wk (.var .z)))) := by
    refine (Cren_case' _ _ _ _ _).trans (.of_eq ?_)
    cren_eq
  exact Cren_congr a ρ (h₁.trans h₂.symm)

theorem proof_Loop_let (b : Tm S .imp (A :: Γ) (.sum B A)) (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ)
    (r : Reg S (C :: Δ) L) :
    LEqv (Loop b ρ (c.Cren ρ.lift r.wk₁)) (Loop (.case b (.inl c.wk₁) (.inr (.var .z))) ρ r) := by
  have hu : LEqv ((LTm.lam (c.Cren ρ.lift (.app .stoup (.var .z)))).ssubst (.lam r))
      (.lam (c.Cren ρ.lift r.wk₁)) := by
    simp only [LTm.ssubst, Cren_ssubst]
    exact .lam_congr (Cren_congr c _ (LEqv.app_lam_wk r.wk₁))
  have hu' : (LTm.lam (c.Cren ρ.lift (.app .stoup (.var .z)))).ssubst
      (.fst (.stoup : Lbl S Δ (.prod (.arr C) (.arr A)) _))
      = .lam (c.Cren ρ.lift (.app (.fst .stoup) (.var .z))) := by
    simp only [LTm.ssubst, Cren_ssubst, LTm.wk, LTm.ren]
  refine (LEqv.fix_congr hu.symm (.refl _)).trans ((LEqv.fix_nat _ _ _).trans
    (LEqv.fix_congr (.refl _) ?_))
  rw [hu']
  refine (proof_LoopBody_ssubst_eqv b ρ (LEqv.fst_pair _ _) (LEqv.snd_pair _ _)).trans ?_
  refine .lam_congr (LEqv.trans ?_ (Cren_case' _ _ _ _ _).symm)
  refine Cren_congr b _ (.case_congr (.refl _) ?_ ?_)
  · refine (LEqv.app_lam_wk _).trans ?_
    have h := (proof_Cren_inl_jump (A := A) (c.wk₁ (C := A)) ρ.lift.lift).wk₁ (B := .sum B A)
    simp only [LTm.wk₁, jump_ren_lift] at h ⊢
    refine LEqv.trans (.of_eq ?_) h.symm
    cren_eq
  · have h := (proof_Cren_inr_var_jump (B := C) (A := A) (ρ.lift (A := A))).wk₁ (B := .sum B A)
    simp only [LTm.wk₁, jump_ren_lift] at h ⊢
    refine LEqv.trans (.of_eq ?_) h.symm
    cren_eq

theorem proof_Cren_let_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) (ρ : Ren Γ Δ) (r : Reg S (C :: Δ) L) :
    LEqv ((Tm.let_ (.iter a b) c).Cren ρ r)
      ((Tm.iter a (.case b (.inl c.wk₁) (.inr (.var .z)))).Cren ρ r) := by
  have e : (Tm.let_ (.iter a b) c).Cren ρ r = (Tm.iter a b).Cren ρ (c.Cren ρ.lift r.wk₁) := rfl
  rw [e, Cren_iter, Cren_iter]
  exact Cren_congr a ρ (.app_congr (proof_Loop_let b c ρ r).wk (.refl _))

theorem proof_Loop_codiag (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) (ρ : Ren Γ Δ)
    (r : Reg S (B :: Δ) L) :
    LEqv (Loop (.iter (.var .z) b.wk₁) ρ r) (Loop (.case b (.var .z) (.inr (.var .z))) ρ r) := by
  have e₁ : LoopBody (.iter (.var .z) b.wk₁) ρ = .lam (.app (Loop b ρ jump).wk (.var .z)) := by
    cren_eq
  have h₁ : LEqv (LoopBody (.iter (.var .z) b.wk₁) ρ)
      (.fix .stoup ((LoopBody b ρ).ssubst
        (.pair ((LTm.lam jump).ssubst (.fst .stoup)) (.snd .stoup)))) := by
    rw [e₁]
    refine (LEqv.arr_eta _).trans ?_
    have h := LEqv.fix_nat (.stoup) (LTm.lam jump) (LoopBody b ρ)
    rwa [LTm.ssubst_stoup] at h
  refine (LEqv.fix_congr (.refl _) h₁).trans ((LEqv.fix_diag _ _).trans
    (LEqv.fix_congr (.refl _) ?_))
  rw [LTm.ssubst_ssubst]
  have hs : LEqv (.fst ((LTm.pair ((LTm.lam jump).ssubst (.fst .stoup)) (.snd .stoup)).ssubst
      (.pair (.stoup : Lbl S Δ (.prod (.arr B) (.arr A)) _) (.snd .stoup))))
      (.lam (jump : Reg S (.sum B A :: Δ) _)) := by
    refine (LEqv.fst_pair _ _).trans ?_
    rw [LTm.ssubst_ssubst]
    refine (LEqv.ssubst_right _ (LEqv.fst_pair _ _)).trans (.of_eq ?_)
    rw [LTm.ssubst_stoup]
  have ht : LEqv (.snd ((LTm.pair ((LTm.lam jump).ssubst (.fst .stoup)) (.snd .stoup)).ssubst
      (.pair (.stoup : Lbl S Δ (.prod (.arr B) (.arr A)) _) (.snd .stoup))))
      (.snd .stoup) :=
    (LEqv.snd_pair _ _).trans (LEqv.snd_pair _ _)
  refine (proof_LoopBody_ssubst_eqv b ρ hs ht).trans ?_
  refine .lam_congr (LEqv.trans ?_ (Cren_case' _ _ _ _ _).symm)
  refine Cren_congr b _ (.case_congr (.refl _) ?_ ?_)
  · refine (LEqv.app_lam_wk _).trans (.of_eq ?_)
    cren_eq
  · have h := (proof_Cren_inr_var_jump (B := B) (A := A) (ρ.lift (A := A))).wk₁
      (B := .sum (.sum B A) A)
    simp only [LTm.wk₁, jump_ren_lift] at h ⊢
    refine LEqv.trans (.of_eq ?_) h.symm
    cren_eq

theorem proof_Cren_codiag (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A))
    (ρ : Ren Γ Δ) (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a (.iter (.var .z) b.wk₁)).Cren ρ r)
      ((Tm.iter a (.case b (.var .z) (.inr (.var .z)))).Cren ρ r) := by
  rw [Cren_iter, Cren_iter]
  exact Cren_congr a ρ (.app_congr (proof_Loop_codiag b ρ r).wk (.refl _))

theorem proof_Loop_unif (h : Tm S .pure (A :: Γ) A') (b : Tm S .imp (A :: Γ) (.sum B A))
    (b' : Tm S .imp (A' :: Γ) (.sum B A')) (ρ : Ren Γ Δ)
    (prem : LEqv ((Tm.case b (.inl (.var .z)) (.inr h.up.wk₁)).Cren ρ.lift jump)
      ((b'.substTop h).Cren ρ.lift jump))
    (r : Reg S (B :: Δ) L) :
    LEqv (Loop b ρ r) (.lam (.app (Loop b' ρ r).wk (h.ren ρ.lift))) := by
  have hp : (LTm.lam (.app .stoup (h.ren ρ.lift)) : Lbl S Δ (.arr A') (.arr A)).Pure :=
    .lam (.app _ .stoup)
  refine LEqv.fix_unif (.lam r) _ (LoopBody b ρ) (LoopBody b' ρ) hp ?_
  refine (proof_LoopBody_ssubst_eqv b ρ (LEqv.fst_pair _ _) (LEqv.snd_pair _ _)).trans ?_
  -- the right side of the premise of fix-unif
  have h₂ : LEqv ((LTm.lam (.app .stoup (h.ren ρ.lift)) : Lbl S Δ (.arr A') (.arr A)).ssubst
      (LoopBody b' ρ)) (.lam ((Tm.case b (.inl (.var .z)) (.inr h.up.wk₁)).Cren ρ.lift jump)) := by
    refine .lam_congr ?_
    refine (LEqv.arr_beta _ _).trans ?_
    rw [← LTm.substTop_eq]
    refine (Cren_lift_substTop b' h ρ jump).trans ?_
    rw [jump_subst_lift]
    exact prem.symm
  refine LEqv.trans ?_ h₂.symm
  refine .lam_congr (LEqv.trans ?_ (Cren_case' _ _ _ _ _).symm)
  refine Cren_congr b _ (.case_congr (.refl _) ?_ ?_)
  · have h₃ := (proof_Cren_inl_var_jump (B := B) (A := A') (ρ.lift (A := A))).wk₁ (B := .sum B A)
    simp only [LTm.wk₁, jump_ren_lift] at h₃ ⊢
    refine LEqv.trans (.of_eq ?_) h₃.symm
    cren_eq
  · have h₃ : LEqv ((Tm.inr (A := B) ((h.up (ε := .imp)).wk₁ (C := A))).Cren ρ.lift.lift jump)
        ((LTm.app (.snd .stoup) (.var .z)).subst₁ ((h.wk₁ (C := A)).ren ρ.lift.lift)) := by
      refine (proof_Cren_inr_jump _ _).trans ?_
      rw [← Tm.up_wk₁]
      exact Cren_up_pure _ _ _
    have h₄ := h₃.wk₁ (B := .sum B A)
    simp only [LTm.wk₁, jump_ren_lift] at h₄ ⊢
    refine ((LEqv.app_lam_wk _).trans (.of_eq ?_)).trans h₄.symm
    simp only [LTm.ssubst, LTm.subst₁, LTm.subst, LTm.ren, LTm.wk, Tm.wk₁, Tm.subst, Subst.cons,
      Tm.up_pure, Tm.ren_ren]
    ren_congr

theorem proof_Cren_unif (a : Tm S .imp Γ A) (h : Tm S .pure (A :: Γ) A')
    (b : Tm S .imp (A :: Γ) (.sum B A)) (b' : Tm S .imp (A' :: Γ) (.sum B A')) (ρ : Ren Γ Δ)
    (prem : LEqv ((Tm.case b (.inl (.var .z)) (.inr h.up.wk₁)).Cren ρ.lift jump)
      ((b'.substTop h).Cren ρ.lift jump))
    (r : Reg S (B :: Δ) L) :
    LEqv ((Tm.iter a b).Cren ρ r) ((Tm.iter (.let_ a h.up) b').Cren ρ r) := by
  have e : (Tm.iter (.let_ a h.up) b').Cren ρ r
      = a.Cren ρ ((h.up (ε := .imp)).Cren ρ.lift (LTm.app (Loop b' ρ r).wk (.var .z)).wk₁) := by
    rw [Cren_iter]; rfl
  rw [e, Cren_iter]
  refine Cren_congr a ρ ?_
  refine ((LEqv.app_congr (proof_Loop_unif h b b' ρ prem r).wk (.refl _)).trans
    (LEqv.app_lam_wk _)).trans ?_
  refine LEqv.symm ((Cren_up_pure h ρ.lift _).trans (.of_eq ?_))
  rw [← LTm.substTop_eq]
  simp only [LTm.substTop, LTm.subst, LTm.substTop_wk, Tm.subst, Subst.cons, Tm.up_pure]

theorem proof_Cren_eqv {a a' : Tm S .imp Γ A} (h : Eqv a a') :
    ∀ {Δ : Ctx S} {L : S.LTy} (ρ : Ren Γ Δ) (r : Reg S (A :: Δ) L),
      LEqv (a.Cren ρ r) (a'.Cren ρ r) := by
  induction h with
  | refl a => intro Δ L ρ r; exact .refl _
  | symm _ ih => intro Δ L ρ r; exact (ih ρ r).symm
  | trans _ _ ih₁ ih₂ => intro Δ L ρ r; exact (ih₁ ρ r).trans (ih₂ ρ r)
  | pop_congr p _ ih => intro Δ L ρ r; exact ih ρ _
  | eop_congr f _ ih => intro Δ L ρ r; exact ih ρ _
  | let_congr _ _ ih₁ ih₂ =>
    intro Δ L ρ r; exact (Cren_congr _ ρ (ih₂ _ _)).trans (ih₁ ρ _)
  | pair_congr _ _ ih₁ ih₂ =>
    intro Δ L ρ r; exact (Cren_congr _ ρ (ih₂ _ _)).trans (ih₁ ρ _)
  | letpair_congr _ _ ih₁ ih₂ =>
    intro Δ L ρ r
    exact (Cren_congr _ ρ (.letpair_congr (.refl _) (ih₂ _ _))).trans (ih₁ ρ _)
  | inl_congr _ ih => intro Δ L ρ r; exact ih ρ _
  | inr_congr _ ih => intro Δ L ρ r; exact ih ρ _
  | case_congr _ _ _ ih₁ ih₂ ih₃ =>
    intro Δ L ρ r
    exact (Cren_congr _ ρ (.slet_congr (.refl _)
      (.case_congr (.refl _) (ih₂ _ _) (ih₃ _ _)))).trans (ih₁ ρ _)
  | abort_congr _ ih => intro Δ L ρ r; exact ih ρ _
  | iter_congr _ _ ih₁ ih₂ =>
    intro Δ L ρ r
    exact (Cren_congr _ ρ (.app_congr (.fix_congr (.refl _) (.lam_congr (ih₂ _ _)))
      (.refl _))).trans (ih₁ ρ _)
  | let_eta a => intro Δ L ρ r; exact .of_eq (proof_Cren_let_eta a ρ r)
  | let_beta v b => intro Δ L ρ r; exact proof_Cren_let_beta v b ρ r
  | let_assoc a b c => intro Δ L ρ r; exact .of_eq (proof_Cren_let_assoc a b c ρ r)
  | pop_bind p a => intro Δ L ρ r; exact .of_eq (proof_Cren_pop_bind p a ρ r)
  | eop_bind f a => intro Δ L ρ r; exact .of_eq (proof_Cren_eop_bind f a ρ r)
  | pair_bind a b => intro Δ L ρ r; exact .of_eq (proof_Cren_pair_bind a b ρ r)
  | inl_bind a => intro Δ L ρ r; exact .of_eq (proof_Cren_inl_bind a ρ r)
  | inr_bind a => intro Δ L ρ r; exact .of_eq (proof_Cren_inr_bind a ρ r)
  | letpair_bind a c => intro Δ L ρ r; exact .of_eq (proof_Cren_letpair_bind a c ρ r)
  | case_bind a b c => intro Δ L ρ r; exact .of_eq (proof_Cren_case_bind a b c ρ r)
  | abort_bind a => intro Δ L ρ r; exact .of_eq (proof_Cren_abort_bind a ρ r)
  | iter_bind a b => intro Δ L ρ r; exact .of_eq (proof_Cren_iter_bind a b ρ r)
  | unit_eta v => intro Δ L ρ r; exact proof_Cren_unit_eta v ρ r
  | pair_beta a b c => intro Δ L ρ r; exact proof_Cren_pair_beta a b c ρ r
  | pair_eta a => intro Δ L ρ r; exact proof_Cren_pair_eta a ρ r
  | let_pair_assoc a c d => intro Δ L ρ r; exact .of_eq (proof_Cren_let_pair_assoc a c d ρ r)
  | case_beta_l a b c => intro Δ L ρ r; exact proof_Cren_case_beta_l a b c ρ r
  | case_beta_r a b c => intro Δ L ρ r; exact proof_Cren_case_beta_r a b c ρ r
  | case_eta a => intro Δ L ρ r; exact proof_Cren_case_eta a ρ r
  | let_case a b c d => intro Δ L ρ r; exact proof_Cren_let_case a b c d ρ r
  | init a b b' => intro Δ L ρ r; exact .of_eq (proof_Cren_init a b b' ρ r)
  | iter_beta a b => intro Δ L ρ r; exact proof_Cren_iter_beta a b ρ r
  | let_iter a b c => intro Δ L ρ r; exact proof_Cren_let_iter a b c ρ r
  | codiag a b => intro Δ L ρ r; exact proof_Cren_codiag a b ρ r
  | unif a h b b' _ ih => intro Δ L ρ r; exact proof_Cren_unif a h b b' ρ (ih ρ.lift jump) r

end Tm

end SSA
