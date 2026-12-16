module

public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Subst.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SameTree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k k' : S.LTy}

namespace CTmD16

theorem proof_den_lam_eta {A : S.Ty} (t : CTmD16 T Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (CTmD16.lam (.app t.wk (.var .z))).den γ = t.den γ := by
  funext a
  show (t.wk (A := A)).den ((γ, a) : I.env (A :: Γ)) (I.val (.var .z) ((γ, a) : I.env (A :: Γ))) = _
  rw [den_wk, I.val_var]
  rfl

theorem proof_den_letpair_eta {A B : S.Ty} (r : CTmD16 T (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (CTmD16.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ := by
  rw [den_subst₁]
  show (r.subst Subst.pair).den ((γ, (I.val v γ).1), (I.val v γ).2) = _
  rw [den_subst]
  show r.den (I.substEnv Subst.wk₂ ((γ, (I.val v γ).1), (I.val v γ).2),
    I.val (.pair (.var (.s .z)) (.var .z))
      (((γ, (I.val v γ).1), (I.val v γ).2) : I.env (B :: A :: Γ))) = _
  rw [I.substEnv_wk₂]
  simp only [ModelD16.val]
  rfl

theorem proof_den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : CTmD16 T (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den]
  cases I.val v γ with
  | inl a =>
    simp only
    rw [den_substTop]
    simp only [ModelD16.val]
    rfl
  | inr b =>
    simp only
    rw [den_substTop]
    simp only [ModelD16.val]
    rfl

theorem proof_den_fix_beta (s : CTmD16 T Γ l (.lab k)) (t : CTmD16 T Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (CTmD16.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ := by
  funext e
  rw [den_ssubst_lab]
  show Tree.bind (Tree.dagger (t.den γ) e) (s.den γ) =
    Tree.bind (t.den γ e) ((CTmD16.pair s (.fix s t)).den γ)
  rw [Tree.dagger_fix, Tree.bind_assoc]
  congr 1
  funext z
  cases z with
  | inl x => exact Tree.ret_bind _ _
  | inr y => rfl

theorem proof_den_fix_nat {m : S.LTy} (s : CTmD16 T Γ l (.lab k')) (u : CTmD16 T Γ k' (.lab k))
    (t : CTmD16 T Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (CTmD16.fix (u.ssubst s) t).den γ =
      (CTmD16.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ := by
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

theorem proof_den_fix_diag {m : S.LTy} (s : CTmD16 T Γ l (.lab k))
    (t : CTmD16 T Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (CTmD16.fix s (.fix .stoup t)).den γ =
      (CTmD16.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ := by
  funext e
  show Tree.bind (Tree.dagger ((CTmD16.fix .stoup t).den γ) e) (s.den γ) =
    Tree.bind (Tree.dagger ((t.ssubst (.pair .stoup (.snd .stoup))).den γ) e) (s.den γ)
  have e1 : (CTmD16.fix (.stoup : CTmD16 T Γ (.prod k m) (.lab (.prod k m))) t).den γ =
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

theorem proof_den_slet_stoup : {P : S.CTy} → (u : CTmD16 T Γ l P) → (γ : I.env Γ) →
    (CTmD16.slet .stoup u).den γ = u.den γ
  | .lab _, u, γ => by
      funext e
      show Tree.bind (u.den γ e) Tree.ret = _
      rw [Tree.bind_ret]
  | .reg, u, γ => by
      show Tree.bind (u.den γ) Tree.ret = _
      rw [Tree.bind_ret]

theorem proof_den_slet_assoc : {P : S.CTy} → (t : CTmD16 T Γ l (.lab k)) → (s : CTmD16 T Γ k (.lab k')) →
    (u : CTmD16 T Γ k' P) → (γ : I.env Γ) →
    (CTmD16.slet t (.slet s u)).den γ = (CTmD16.slet (.slet t s) u).den γ
  | .lab _, t, s, u, γ => by
      funext e
      show Tree.bind (Tree.bind (u.den γ e) (s.den γ)) (t.den γ) =
        Tree.bind (u.den γ e) fun x => Tree.bind (s.den γ x) (t.den γ)
      rw [Tree.bind_assoc]
  | .reg, t, s, u, γ => by
      show Tree.bind (Tree.bind (u.den γ) (s.den γ)) (t.den γ) =
        Tree.bind (u.den γ) fun x => Tree.bind (s.den γ x) (t.den γ)
      rw [Tree.bind_assoc]

end CTmD16

end Ref

end SSA
