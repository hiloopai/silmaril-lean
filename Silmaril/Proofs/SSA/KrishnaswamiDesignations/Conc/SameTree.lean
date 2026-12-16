module

public import Silmaril.SSA.Krishnaswami9BA.Conc.SameTree.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Generic/Calculus/Conc/SameTree.lean
   Revision 311db28ddf11fee11b2e8cc2f9234134fc68839f. See docs/ssa/ssa-v2/krishnaswami-designations.md. -/

public section

namespace SSA.Designated

open _root_.SSA.Ref

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Interpretation 𝔸 𝒟 W} {T : ThrModel I 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l k k' : S.LTy}

namespace CTm

theorem proof_den_lam_eta {A : S.Ty} (t : CTm T Γ ξ l (.lab (.arr A))) (γ : I.env Γ) :
    (CTm.lam (.app t.wk (.var .z))).den γ = t.den γ := by
  funext a
  show (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) (I.val (.var .z) ((γ, a) : I.env (A :: Γ))) = _
  rw [den_wk, I.val_var]
  rfl

theorem proof_den_letpair_eta {A B : S.Ty} (r : CTm T (.prod A B :: Γ) ξ.c l .reg)
    (v : Tm S .pure ξ.ctx (.prod A B)) (γ : I.env Γ) :
    (CTm.letpair v (r.subst MSubst.pair)).den γ = (r.subst₁ v).den γ := by
  rw [den_subst₁]
  show (r.subst MSubst.pair).den ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) = _
  rw [den_subst]
  show r.den (I.substEnv Subst.wk₂ ((γ, (I.val v.lg γ).1), (I.val v.lg γ).2),
    I.val (.pair (.var (.s .z)) (.var .z))
      (((γ, (I.val v.lg γ).1), (I.val v.lg γ).2) : I.env (B :: A :: Γ))) = _
  rw [I.substEnv_wk₂]
  simp only [Interpretation.val]
  rfl

theorem proof_den_case_eta {A B : S.Ty} (v : Tm S .pure ξ.ctx (.sum A B))
    (r : CTm T (.sum A B :: Γ) ξ.c l .reg) (γ : I.env Γ) :
    (CTm.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den]
  cases I.val v.lg γ with
  | inl a =>
    simp only
    rw [den_substTop]
    simp only [Interpretation.val, Tm.lg, Tm.ren]
    rfl
  | inr b =>
    simp only
    rw [den_substTop]
    simp only [Interpretation.val, Tm.lg, Tm.ren]
    rfl

theorem proof_den_fix_beta (s : CTm T Γ ξ l (.lab k)) (t : CTm T Γ ξ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (CTm.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ := by
  funext e
  rw [den_ssubst_lab]
  show Tree.bind (Tree.dagger (t.den γ) e) (s.den γ) =
    Tree.bind (t.den γ e) ((CTm.pair s (.fix s t)).den γ)
  rw [Tree.dagger_fix, Tree.bind_assoc]
  congr 1
  funext z
  cases z with
  | inl x => exact Tree.ret_bind _ _
  | inr y => rfl

theorem proof_den_fix_nat {m : S.LTy} (s : CTm T Γ ξ l (.lab k')) (u : CTm T Γ ξ k' (.lab k))
    (t : CTm T Γ ξ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (CTm.fix (u.ssubst s) t).den γ =
      (CTm.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ := by
  funext e
  show Tree.bind (Tree.dagger (t.den γ) e) ((u.ssubst s).den γ) =
    Tree.bind (Tree.dagger ((t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))).den γ) e)
      (s.den γ)
  have e1 : (u.ssubst s).den γ = fun x => Tree.bind (u.den γ x) (s.den γ) := den_ssubst u s γ
  have e2 : (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup))).den γ =
      fun x => Tree.bind (t.den γ x) (Sum.elim
        (fun y => Tree.bind (u.den γ y) fun z => Tree.ret (Sum.inl z))
        fun x' => Tree.ret (Sum.inr x')) := by
    funext x
    rw [den_ssubst_lab]
    congr 1
    funext z
    cases z with
    | inl y =>
      show (u.ssubst (.fst .stoup)).den γ y = _
      rw [den_ssubst_lab]
      rfl
    | inr x' => rfl
  rw [e1, e2, ← Tree.dagger_bind, Tree.bind_assoc]

theorem proof_den_fix_diag {m : S.LTy} (s : CTm T Γ ξ l (.lab k))
    (t : CTm T Γ ξ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (CTm.fix s (.fix .stoup t)).den γ =
      (CTm.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ := by
  funext e
  show Tree.bind (Tree.dagger ((CTm.fix .stoup t).den γ) e) (s.den γ) =
    Tree.bind (Tree.dagger ((t.ssubst (.pair .stoup (.snd .stoup))).den γ) e) (s.den γ)
  have e1 : (CTm.fix (.stoup : CTm T Γ ξ (.prod k m) (.lab (.prod k m))) t).den γ =
      Tree.dagger (t.den γ) := by
    funext x
    show Tree.bind (Tree.dagger (t.den γ) x) Tree.ret = _
    rw [Tree.bind_ret]
  have e2 : (t.ssubst (.pair .stoup (.snd .stoup))).den γ =
      fun x => Tree.bind (t.den γ x) (Sum.elim Tree.ret fun x' => Tree.ret (Sum.inr x')) := by
    funext x
    rw [den_ssubst_lab]
    congr 1
    funext z
    cases z <;> rfl
  rw [e1, e2, Tree.dagger_codiag]

theorem proof_den_slet_stoup : {P : S.CTy} → (u : CTm T Γ ξ l P) → (γ : I.env Γ) →
    (CTm.slet .stoup u).den γ = u.den γ
  | .lab _, u, γ => by
      funext e
      show Tree.bind (u.den γ e) Tree.ret = _
      rw [Tree.bind_ret]
  | .reg, u, γ => by
      show Tree.bind (u.den γ) Tree.ret = _
      rw [Tree.bind_ret]

theorem proof_den_slet_assoc : {P : S.CTy} → (t : CTm T Γ ξ l (.lab k)) → (s : CTm T Γ ξ k (.lab k')) →
    (u : CTm T Γ ξ k' P) → (γ : I.env Γ) →
    (CTm.slet t (.slet s u)).den γ = (CTm.slet (.slet t s) u).den γ
  | .lab _, t, s, u, γ => by
      funext e
      show Tree.bind (Tree.bind (u.den γ e) (s.den γ)) (t.den γ) =
        Tree.bind (u.den γ e) fun x => Tree.bind (s.den γ x) (t.den γ)
      rw [Tree.bind_assoc]
  | .reg, t, s, u, γ => by
      show Tree.bind (Tree.bind (u.den γ) (s.den γ)) (t.den γ) =
        Tree.bind (u.den γ) fun x => Tree.bind (s.den γ x) (t.den γ)
      rw [Tree.bind_assoc]

end CTm

end Ref

end SSA.Designated
