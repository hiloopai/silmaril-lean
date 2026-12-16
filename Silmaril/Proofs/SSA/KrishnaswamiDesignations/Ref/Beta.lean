module

public import Silmaril.SSA.KrishnaswamiDec16.Ref.Beta.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Equal.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Ref.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Ref/Beta.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

open scoped Pointwise

namespace Ref

-- `I♭` is the interpretation of a model `I` with a machine (`I.toInterpretation`).
local postfix:max "♭" => Model.toInterpretation

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {Γ : Ctx S} {l k k' : S.LTy}

namespace RTm

theorem proof_den_lam_eta {A : S.Ty} (t : RTm I♭ Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (RTm.lam (.app t.wk (.var .z))).den γ = t.den γ := by
  funext a
  show (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) (I.val (.var .z) ((γ, a) : I.env (A :: Γ))) = _
  rw [den_wk, I.val_var]
  rfl

theorem proof_den_letpair_eta {A B : S.Ty} (r : RTm I♭ (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (RTm.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ := by
  rw [den_subst₁]
  show (r.subst Subst.pair).den ((γ, (I.val v γ).1), (I.val v γ).2) = _
  rw [den_subst]
  show r.den (I.substEnv Subst.wk₂ ((γ, (I.val v γ).1), (I.val v γ).2),
    I.val (.pair (.var (.s .z)) (.var .z))
      (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ))) = _
  rw [I.substEnv_wk₂]
  simp only [Interpretation.val]
  rfl

theorem proof_den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : RTm I♭ (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (RTm.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den]
  cases I.val v γ with
  | inl a =>
    simp only
    rw [den_substTop]
    simp only [Interpretation.val]
    rfl
  | inr b =>
    simp only
    rw [den_substTop]
    simp only [Interpretation.val]
    rfl

theorem proof_den_fix_beta (s : RTm I♭ Γ l (.lab k)) (t : RTm I♭ Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (RTm.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ := by
  rw [den_ssubst]
  funext e
  show Tree.bind (Tree.dagger (t.den γ) e) (s.den γ) =
    Tree.bind (t.den γ e) ((RTm.pair s (.fix s t)).den γ)
  rw [Tree.dagger_fix, Tree.bind_assoc]
  congr 1
  funext z
  cases z with
  | inl x => exact Tree.ret_bind _ _
  | inr y => rfl

theorem proof_den_fix_nat {m : S.LTy} (s : RTm I♭ Γ l (.lab k')) (u : RTm I♭ Γ k' (.lab k))
    (t : RTm I♭ Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (RTm.fix (u.ssubst s) t).den γ =
      (RTm.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ := by
  funext e
  show Tree.bind (Tree.dagger (t.den γ) e) ((u.ssubst s).den γ) =
    Tree.bind (Tree.dagger ((t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))).den γ) e)
      (s.den γ)
  have e1 : (u.ssubst s).den γ = fun x => Tree.bind (u.den γ x) (s.den γ) := den_ssubst u s γ
  have e2 : (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))).den γ =
      fun x => Tree.bind (t.den γ x) (Sum.elim
        (fun y => Tree.bind (u.den γ y) fun z => Tree.ret (Sum.inl z))
        fun x' => Tree.ret (Sum.inr x')) := by
    rw [den_ssubst]
    funext x
    show Tree.bind (t.den γ x) _ = _
    congr 1
    funext z
    cases z with
    | inl y =>
      show (u.ssubst (.fst .stoup)).den γ y = _
      rw [den_ssubst]
      rfl
    | inr x' => rfl
  rw [e1, e2, ← Tree.dagger_bind, Tree.bind_assoc]

theorem proof_den_fix_diag {m : S.LTy} (s : RTm I♭ Γ l (.lab k))
    (t : RTm I♭ Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (RTm.fix s (.fix .stoup t)).den γ =
      (RTm.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ := by
  funext e
  show Tree.bind (Tree.dagger ((RTm.fix .stoup t).den γ) e) (s.den γ) =
    Tree.bind (Tree.dagger ((t.ssubst (.pair .stoup (.snd .stoup))).den γ) e) (s.den γ)
  have e1 : (RTm.fix (.stoup : RTm I♭ Γ (.prod k m) (.lab (.prod k m))) t).den γ =
      Tree.dagger (t.den γ) := by
    funext x
    show Tree.bind (Tree.dagger (t.den γ) x) Tree.ret = _
    rw [Tree.bind_ret]
  have e2 : (t.ssubst (.pair .stoup (.snd .stoup))).den γ =
      fun x => Tree.bind (t.den γ x) (Sum.elim Tree.ret fun x' => Tree.ret (Sum.inr x')) := by
    rw [den_ssubst]
    funext x
    show Tree.bind (t.den γ x) _ = _
    congr 1
    funext z
    cases z <;> rfl
  rw [e1, e2, Tree.dagger_codiag]

end RTm

theorem AgreeLab.proof_fixUnique (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW1 : NomSepAlg.W1 𝔸 W) {O : S.Ty} {K : LTyR I♭ Γ k}
    {M : LTyR I♭ (O :: Γ) k'} {s : RTm I♭ Γ l (.lab k)} {t : RTm I♭ Γ (.prod k k') (.lab k')}
    {u : RTm I♭ Γ l (.lab k')}
    (ρ : I.ty O → I.ty O → Prop) (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n))
    (hwf : WellFounded ρ) (ht : TypLab (.prod K.wk (M.lower ρ hρ)) t.wk M)
    (hu : AgreeLab u (t.ssubst (.pair s u)) M.ex) : AgreeLab u (.fix s t) M.ex := fun γ e => by
  have hM := Machine.withGhost_equivariant (El := TyDen I.base) hE
  have hN := Machine.withGhost_noInvent (El := TyDen I.base) hI hW1
  have hc : ∀ x n, I.M.Triple (t.den γ x) {h | (x, h) ∈ M.post (γ, n)}
      (sumPost (K.post γ) {p | ∃ m, ρ m n ∧ p ∈ M.post (γ, m)}) := fun x n => by
    have := ht (γ, n) x
    rwa [RTm.den_wk, LTyR.post_prod, LTyR.post_wk, LTyR.post_lower] at this
  have hu' : ∀ x n, I.M.Agree (u.den γ x) (Tree.bind (t.den γ x) (Sum.elim (s.den γ) (u.den γ)))
      {h | (x, h) ∈ M.post (γ, n)} := fun x n => by
    have h := hu γ x
    rw [RTm.den_ssubst] at h
    have e : (RTm.slet (.pair s u) t).den γ x =
        Tree.bind (t.den γ x) (Sum.elim (s.den γ) (u.den γ)) := by
      show Tree.bind (t.den γ x) _ = _
      congr 1
      funext z
      cases z <;> rfl
    rw [e] at h
    refine h.mono fun w hw => ?_
    rw [LTyR.at_ex]
    exact ⟨n, hw⟩
  intro h hh
  rw [LTyR.at_ex] at hh
  obtain ⟨n, hn⟩ := hh
  exact Machine.Agree.dagger_unique hM hN (t.funSupports_den γ) (s.funSupports_den γ)
    (u.funSupports_den γ) hwf (I := fun n => M.post (γ, n)) (sL := fun n => supp γ ∪ supp n)
    (K.supports_post γ)
    (fun n => by
      rw [← LTyR.post_lower ρ hρ, ← supp_cons]
      exact (M.lower ρ hρ).supports_post (γ, n)) hc hu' e n h hn

theorem VEqv.proof_sound {Γ : Ctx S} {A : S.Ty} {v w : Tm S .pure Γ A} (h : VEqv v w) :
    I.ValEq v w := by
  induction h with
  | refl v => exact fun _ => rfl
  | symm _ ih => exact fun γ => (ih γ).symm
  | trans _ _ ih ih' => exact fun γ => (ih γ).trans (ih' γ)
  | pop_congr p _ ih => exact fun γ => by simp only [Interpretation.val]; rw [ih γ]
  | let_congr _ _ ih ih' => exact fun γ => by simp only [Interpretation.val]; rw [ih γ, ih']
  | pair_congr _ _ ih ih' => exact fun γ => by simp only [Interpretation.val]; rw [ih γ, ih' γ]
  | letpair_congr _ _ ih ih' => exact fun γ => by simp only [Interpretation.val]; rw [ih γ, ih']
  | inl_congr _ ih => exact fun γ => by simp only [Interpretation.val]; rw [ih γ]
  | inr_congr _ ih => exact fun γ => by simp only [Interpretation.val]; rw [ih γ]
  | case_congr _ _ _ ih ih₁ ih₂ =>
    exact fun γ => by
      simp only [Interpretation.val]
      rw [ih γ]
      cases I.val _ γ with
      | inl a => exact ih₁ _
      | inr b => exact ih₂ _
  | @abort_congr _ _ v _ _ ih => exact fun γ => (I.val v γ).elim
  | let_beta v e =>
    exact fun γ => by
      rw [Tm.subst₁, I.val_subst, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
  | pair_beta v w e =>
    exact fun γ => by
      rw [Tm.subst₂, I.val_subst, I.substEnv_cons, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
  | pair_eta v e =>
    exact fun γ => by
      rw [Tm.subst₁, I.val_subst, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
      rw [I.val_subst]
      show I.val e (I.substEnv Subst.wk₂ ((γ, (I.val v γ).1), (I.val v γ).2),
        I.val (.pair (.var (.s .z)) (.var .z))
          (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (_ :: _ :: _))) = _
      rw [I.substEnv_wk₂]
      simp only [Interpretation.val]
      rfl
  | case_beta_l v e e' =>
    exact fun γ => by
      rw [Tm.subst₁, I.val_subst, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
  | case_beta_r v e e' =>
    exact fun γ => by
      rw [Tm.subst₁, I.val_subst, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
  | case_eta v e =>
    exact fun γ => by
      rw [Tm.subst₁, I.val_subst, I.substEnv_cons, I.substEnv_id]
      simp only [Interpretation.val]
      cases I.val v γ with
      | inl a =>
        simp only
        rw [Tm.substTop, I.val_subst, I.substEnv_cons, I.substEnv_wk]
        simp only [Interpretation.val]
        rfl
      | inr b =>
        simp only
        rw [Tm.substTop, I.val_subst, I.substEnv_cons, I.substEnv_wk]
        simp only [Interpretation.val]
        rfl
  | zero_eta v e => exact fun γ => (I.val v γ).elim
  | unit_eta v => exact fun _ => rfl

end Ref

end SSA.Designated
