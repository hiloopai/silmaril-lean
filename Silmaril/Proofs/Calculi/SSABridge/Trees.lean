module

public import Silmaril.Proofs.Calculi.SSABridge.TreeValues

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope (BoundCtx)
open Isotope.Semantics Isotope.LetParIter
open Isotope.Parallel (Derivation)
open SSA (Tree)

variable {N W : Type} [DecidableEq N] [Infinite N] [SSA.NomSepAlg N W]
  {S : SSA.Sig} (I : SSA.Ref.Model N S W)

section Transport

variable {X X' Y Y' : Type} {A B : S.Ty}

private theorem cast_bind (h : X = X') (k : Y = Y') (t : I.T X) (f : X → I.T Y) (g : X' → I.T Y')
    (hg : ∀ x, g (cast h x) = cast (congrArg I.T k) (f x)) :
    Tree.bind (cast (congrArg I.T h) t) g = cast (congrArg I.T k) (Tree.bind t f) := by
  cases h
  cases k
  exact congrArg (Tree.bind t) (funext hg)

private theorem pack_bind (t : I.T (I.ty A)) (f : I.ty A → I.T (I.ty B))
    (g : Ty.denote I.base (typeCode A) → I.T (Ty.denote I.base (typeCode B)))
    (hg : ∀ x, g (pack I x) = packTree I (f x)) :
    Tree.bind (packTree I t) g = packTree I (Tree.bind t f) :=
  cast_bind I (carrier I A) (carrier I B) t f g hg

private theorem cast_inter (h : X = X') (k : Y = Y') (t : I.T X) (u : I.T Y) :
    I.sch.inter (cast (congrArg I.T h) t) (cast (congrArg I.T k) u) =
      cast (congrArg I.T (congrArg₂ Prod h k)) (I.sch.inter t u) := by cases h; cases k; rfl

private theorem pack_inter (t : I.T (I.ty A)) (u : I.T (I.ty B)) :
    I.sch.inter (packTree I t) (packTree I u) = packTree I (A := .prod A B) (I.sch.inter t u) :=
  cast_inter I (carrier I A) (carrier I B) t u

private theorem cast_loop (h : X = X') (k : Y = Y') (f : X → I.T (Y ⊕ X))
    (g : X' → I.T (Y' ⊕ X')) (x : X)
    (hg : ∀ a, g (cast h a) = cast (congrArg I.T (congrArg₂ Sum k h)) (f a)) :
    Tree.dagger g (cast h x) = cast (congrArg I.T k) (Tree.dagger f x) := by
  cases h
  cases k
  exact congrArg (fun c => Tree.dagger c x) (funext hg)

private theorem pack_loop (f : I.ty A → I.T (I.ty (.sum B A)))
    (g : Ty.denote I.base (typeCode A) → I.T (Ty.denote I.base (typeCode (.sum B A))))
    (x : I.ty A) (hg : ∀ a, g (pack I a) = packTree I (f a)) :
    Tree.dagger g (pack I x) = packTree I (A := B) (Tree.dagger f x) :=
  cast_loop I (carrier I A) (carrier I B) f g x hg

end Transport

variable {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy}

private theorem env_cons {A : S.Ty} (γ : I.env Γ) (x : I.ty A) :
    environment I (Γ := A :: Γ) (γ, x) = (environment I γ).snoc (pack I x) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem lower_den (t : SSA.Ref.RTm I Γ L P) {c : Code S (P.ext Γ).length}
    (h : lower t = some c) :
    ∃ d : Derivation (Op S) .nil (context (P.ext Γ)) c (typeCode L.erase),
      ∀ γ, evaluate I d (environment I γ) = packTree I (source I t γ) := by
  induction t <;>
    simp only [lower, bind, pure, Option.bind_eq_some_iff, Option.some.injEq, reduceCtorEq] at h
  case stoup =>
    subst c
    refine ⟨.bv, fun γ => ?_⟩
    rw [eval_bv, source, SSA.Ref.RTm.den, pack_ret]
    rfl
  case top =>
    subst c
    exact ⟨.abort .bv, fun γ => γ.2.elim⟩
  case lam t ih => exact ih h
  case abort v =>
    subst c
    exact ⟨.abort (parDerivation v), fun γ => (I.val v γ).elim⟩
  case app t v ih =>
    obtain ⟨_, ht, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih ht
    refine ⟨Typing.instantiate d (parDerivation v), fun γ => ?_⟩
    rw [eval_inst I _ _ _ _ (evaluate_value I v γ)]
    exact hd (γ, I.val v γ)
  case let_ v r ih =>
    obtain ⟨_, hr, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hr
    refine ⟨.let₁ (parDerivation v) d, fun γ => ?_⟩
    rw [eval_let, evaluate_value, Tree.ret_bind]
    exact hd (γ, I.val v γ)
  case op f v r ih =>
    obtain ⟨_, hr, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hr
    refine ⟨.let₁ (.op (f := Op.imp f) (parDerivation v)) d, fun γ => ?_⟩
    rw [eval_let, eval_op, evaluate_value, Tree.ret_bind, eval_imp, source, SSA.Ref.RTm.den]
    exact pack_bind I _ _ _ (fun a => hd (γ, a))
  case letpair v r ih =>
    obtain ⟨_, hr, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hr
    refine ⟨.let₂ (parDerivation v) d, fun γ => ?_⟩
    rw [eval_split, evaluate_value, Tree.ret_bind, pack_pair I (I.val v γ).1 (I.val v γ).2]
    exact hd ((γ, _), _)
  case case v r s ih ik =>
    obtain ⟨_, hr, _, hs, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hr
    obtain ⟨e, he⟩ := ik hs
    refine ⟨.case (parDerivation v) d e, fun γ => ?_⟩
    rw [eval_case, evaluate_value, Tree.ret_bind, source, SSA.Ref.RTm.den]
    cases I.val v γ with
    | inl a => rw [pack_inl]; exact hd (γ, a)
    | inr b => rw [pack_inr]; exact he (γ, b)
  case par r s t ih ik il =>
    obtain ⟨_, hr, _, hs, _, ht, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hr
    obtain ⟨e, he⟩ := ik hs
    obtain ⟨f, hf⟩ := il ht
    refine ⟨.let₂ (.par d e) f, fun γ => ?_⟩
    rw [eval_split, eval_par, hd, he, pack_inter]
    refine pack_bind I _ _ _ ?_
    rintro ⟨x, y⟩
    rw [pack_pair]
    exact hf ((γ, x), y)
  case fst M M' t ih =>
    obtain ⟨_, ht, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih ht
    refine ⟨Typing.instantiate (Typing.underBinder d) (.inl .bv), ?_⟩
    rintro ⟨γ, a⟩
    refine (eval_inst I _ _ _ (pack I (A := .sum M.erase M'.erase) (.inl a)) ?_).trans ?_
    · rw [eval_inl, eval_bv, Tree.ret_bind, pack_inl]
      rfl
    · rw [env_cons, eval_under]
      exact hd (γ, .inl a)
  case snd M M' t ih =>
    obtain ⟨_, ht, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih ht
    refine ⟨Typing.instantiate (Typing.underBinder d) (.inr .bv), ?_⟩
    rintro ⟨γ, a⟩
    refine (eval_inst I _ _ _ (pack I (A := .sum M.erase M'.erase) (.inr a)) ?_).trans ?_
    · rw [eval_inr, eval_bv, Tree.ret_bind, pack_inr]
      rfl
    · rw [env_cons, eval_under]
      exact hd (γ, .inr a)
  case pair t u ih ik =>
    obtain ⟨_, ht, _, hu, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih ht
    obtain ⟨e, he⟩ := ik hu
    refine ⟨.case .bv (Typing.underBinder d) (Typing.underBinder e), ?_⟩
    rintro ⟨γ, a⟩
    rw [env_cons, eval_case, eval_bv, Tree.ret_bind, BoundEnv.snoc_zero]
    cases a with
    | inl x => rw [pack_inl, Sum.elim_inl, eval_under]; exact hd (γ, x)
    | inr y => rw [pack_inr, Sum.elim_inr, eval_under]; exact he (γ, y)
  case slet P t u ih ik =>
    obtain ⟨_, hu, _, ht, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih ht
    obtain ⟨e, he⟩ := ik hu
    cases P with
    | reg =>
      refine ⟨.let₁ e d, fun γ => ?_⟩
      rw [eval_let, he]
      exact pack_bind I _ _ _ (fun a => hd (γ, a))
    | lab =>
      refine ⟨.let₁ e (Typing.underBinder d), ?_⟩
      rintro ⟨γ, a⟩
      rw [eval_let, he]
      refine pack_bind I _ _ _ (fun b => ?_)
      rw [env_cons, eval_under]
      exact hd (γ, b)
  case fix L' M s t ih ik =>
    obtain ⟨_, ht, _, hs, rfl⟩ := h
    obtain ⟨d, hd⟩ := ih hs
    obtain ⟨e, he⟩ := ik ht
    refine ⟨.let₁ (.iter .bv (Typing.underBinder e)) (Typing.underBinder d), ?_⟩
    rintro ⟨γ, a⟩
    rw [eval_let, eval_iter, eval_bv, Tree.ret_bind, env_cons, BoundEnv.snoc_zero]
    have loop := pack_loop I (A := M.erase) (B := L'.erase) (t.den γ)
      (fun x => evaluate I (Typing.underBinder e) (((environment I γ).snoc (pack I a)).snoc x))
      a (fun x => (eval_under I e _ _ _).trans (he (γ, x)))
    refine (congrArg (fun q => Tree.bind q _) loop).trans ?_
    exact pack_bind I _ _ _ (fun x => (eval_under I d _ _ _).trans (hd (γ, x)))

end Silmaril.Calculi.SSABridge.Parallel.Proofs
