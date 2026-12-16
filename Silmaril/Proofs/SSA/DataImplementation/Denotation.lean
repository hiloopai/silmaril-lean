module

public import Silmaril.SSA.DataImplementation.Reduct.Thms
public import Silmaril.SSA.SpawnLaws.Image.Thms
import Silmaril.SSA.Krishnaswami.Seg.Trees.Thms

public section

namespace SSA.Ref.DataImplementation.Values.Proofs

open Nom Machine ImplementationMaps Silmaril.SSA.SpawnLaws

private theorem square_bind {S : ActSig} {X Y X' Y' : Type} (d : X' ≃ X) (e : Y' ≃ Y)
    {c : Tree S.R X} {t : Tree S.R X'} {k : X → Tree S.R Y} {m : X' → Tree S.R Y'}
    (h : c = recode d t) (j : ∀ x, k (d x) = recode e (m x)) :
    Tree.bind c k = recode e (Tree.bind t m) := by
  simp only [h, recode, Tree.bind_assoc, Tree.ret_bind, j]

private theorem square_loop {S : ActSig} {X Y X' Y' : Type} (d : X' ≃ X) (e : Y' ≃ Y)
    {f : X → Tree S.R (Y ⊕ X)} {g : X' → Tree S.R (Y' ⊕ X')}
    (h : ∀ x, f (d x) = recode (e.sumCongr d) (g x)) (x : X') :
    Tree.dagger f (d x) = recode e (Tree.dagger g x) := by
  rw [recode, Tree.dagger_bind]
  apply Tree.dagger_unif
  intro z
  rw [h, recode, Tree.bind_assoc]
  apply congrArg (Tree.bind _)
  funext q
  cases q <;> simp only [Sum.elim_inl, Sum.elim_inr, Tree.ret_bind] <;> rfl

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {F : Image S T} {I : Model 𝔸 S W} {J : Model 𝔸 T W}
  (V : Values F I J) (C : Calls F J) {Γ : Ctx S} {l k : S.LTy}

theorem call_den {A B Δ m} (c : Call J A B) (v : Tm T .pure Δ A)
    (r : RTm J (B :: Δ) m .reg) (γ : J.env Δ) :
    (c.run v r).den γ = Tree.bind (c.tree (J.val v γ)) (fun x => r.den (γ, x)) := by
  cases c <;> simp only [Call.run, Call.tree, RTm.den, RTm.den_subst, argument_env]

private theorem new_den {Δ m N} (h : N = .base J.loc) (r : RTm J (N :: Δ) m .reg) (γ : J.env Δ) :
    (newAt h r).den γ = Tree.bind J.new (fun a => r.den (γ, h.symm ▸ J.ofName a)) := by
  subst N
  rfl

private def Expanded (l : S.LTy) :
    (p : S.CTy) → Sem I l p → Sem J (F.lab l) (F.sort p) → Prop
  | .reg, c, t => expand (V.fullCode C) c = recode (V.lab l) t
  | .lab k, c, t => ∀ x, expand (V.fullCode C) (c (V.lab k x)) = recode (V.lab l) (t x)

private theorem act (f : S.EOp) (x : J.ty (F.ty (S.esrc f))) :
    expand (V.fullCode C) (I.act f (V.ty (S.esrc f) x)) =
      recode (V.ty (S.etrg f)) ((C f).tree x) := by
  refine (expand_op (V.fullCode C) ⟨.inl f, V.ty (S.esrc f) x⟩).trans ?_
  exact congrArg (fun y => recode (V.ty (S.etrg f)) ((C f).tree y))
    ((V.ty (S.esrc f)).symm_apply_apply x)

private theorem den {p : S.CTy} (t : RTm I Γ l p) (ht : Sequential t) (γ : J.env (F.ctx Γ)) :
    Expanded V C l p (t.den (V.env Γ γ)) ((V.term C t).den γ) := by
  induction t with
  | stoup => intro x; simp only [term, RTm.den, expand_ret, recode, Tree.ret_bind]
  | fst t i => exact fun x => i ht γ (.inl x)
  | snd t i => exact fun x => i ht γ (.inr x)
  | pair s t i j =>
    rintro (x | y)
    · exact i ht.1 γ x
    · exact j ht.2 γ y
  | top => exact fun x => x.elim
  | lam r i => exact fun x => i ht (γ, x)
  | @fix Γ L L₁ M s t i j =>
    intro x
    simp only [term, RTm.den, expand_bind, expand_dagger]
    refine square_bind (V.lab L₁) (V.lab L) ?_ (i ht.1 γ)
    apply square_loop (V.lab M) (V.lab L₁)
    exact j ht.2 γ
  | app t v i =>
    simp only [Expanded, term, RTm.den, ← V.val v γ]
    exact i ht γ _
  | let_ v r i =>
    simp only [Expanded, term, RTm.den, ← V.val v γ]
    exact i ht (γ, J.val (F.value v) γ)
  | op f v r i =>
    simp only [Expanded, term, RTm.den, ← V.val v γ, call_den, expand_bind]
    exact square_bind _ _ (act V C f _) (fun x => i ht (γ, x))
  | letpair v r i =>
    simp only [Expanded, term, RTm.den, ← V.val v γ]
    let x := J.val (F.value v) γ
    exact i ht ((γ, x.1), x.2)
  | case v r s i j =>
    simp only [Expanded, term, RTm.den, ← V.val v γ]
    cases J.val (F.value v) γ with
    | inl x => exact i ht.1 (γ, x)
    | inr x => exact j ht.2 (γ, x)
  | abort v => exact (J.val (F.value v) γ).elim
  | @slet Γ l m p t u i j =>
    cases p with
    | reg =>
      simp only [Expanded, term, RTm.den, expand_bind]
      exact square_bind _ _ (j ht.2 γ) (i ht.1 γ)
    | lab k =>
      intro x
      simp only [term, RTm.den, expand_bind]
      exact square_bind _ _ (j ht.2 γ x) (i ht.1 γ)
  | inhale A P r i =>
    simp only [Expanded, term, RTm.den, expand_bind]
    exact square_bind (V.ty A) _ (expand_op (V.fullCode C) ⟨.inr (.inhale A), _⟩)
      (fun x => i ht (γ, x))
  | exhale A P r i =>
    simp only [Expanded, term, RTm.den, expand_bind]
    exact square_bind (V.ty A) _ (expand_op (V.fullCode C) ⟨.inr (.exhale A), _⟩)
      (fun x => i ht (γ, x))
  | observe A P r i =>
    simp only [Expanded, term, RTm.den, expand_bind]
    exact square_bind (V.ty A) _ (expand_op (V.fullCode C) ⟨.inr (.observe A), _⟩)
      (fun x => i ht (γ, x))
  | new r i =>
    simp only [Expanded, term, RTm.den, expand_bind, new_den]
    have h : expand (V.fullCode C) I.new = J.new := expand_op (V.fullCode C) ⟨.inr .new, ()⟩
    rw [h, recode, Tree.bind_assoc]
    apply congrArg (Tree.bind J.new)
    funext n
    rw [← V.name n]
    exact i ht (γ, (show J.ty (F.base I.loc) from V.loc.symm ▸ J.ofName n))
  | par => exact ht.elim

theorem region_den (r : RTm I Γ l .reg) (h : Sequential r) (γ : J.env (F.ctx Γ)) :
    expand (V.fullCode C) (r.den (V.env Γ γ)) = recode (V.lab l) ((V.term C r).den γ) :=
  den V C r h γ

theorem label_den (t : RTm I Γ l (.lab k)) (h : Sequential t) (γ : J.env (F.ctx Γ))
    (x : J.lab (F.lab k)) :
    expand (V.fullCode C) (t.den (V.env Γ γ) (V.lab k x)) = recode (V.lab l) ((V.term C t).den γ x) :=
  den V C t h γ x

variable (red : I.mach = V.machine C) (hm : J.mach.Equivariant) (hi : J.mach.NoInvent)
  (hw : NomSepAlg.W1 𝔸 W)

include red hm hi hw in
theorem region_out (r : RTm I Γ l .reg) (h : Sequential r) (γ : J.env (F.ctx Γ))
    {w : W} (safe : ¬ I.M.Faults (r.den (V.env Γ γ)) w) :
    I.M.out (r.den (V.env Γ γ)) w =
      onOut (V.lab l) (V.lab_smul l) (J.M.out ((V.term C r).den γ) w) := by
  rw [V.tree_out C red hm hi hw (r.supports_den _) safe, region_den V C r h γ]
  exact recode_out _ _ (V.lab_smul l) (withGhost_equivariant hm)

include red hm hi hw in
theorem label_out (t : RTm I Γ l (.lab k)) (h : Sequential t) (γ : J.env (F.ctx Γ))
    (x : J.lab (F.lab k)) {w : W} (safe : ¬ I.M.Faults (t.den (V.env Γ γ) (V.lab k x)) w) :
    I.M.out (t.den (V.env Γ γ) (V.lab k x)) w =
      onOut (V.lab l) (V.lab_smul l) (J.M.out ((V.term C t).den γ x) w) := by
  rw [V.tree_out C red hm hi hw ((t.funSupports_den _).apply _) safe, label_den V C t h γ x]
  exact recode_out _ _ (V.lab_smul l) (withGhost_equivariant hm)

end SSA.Ref.DataImplementation.Values.Proofs
