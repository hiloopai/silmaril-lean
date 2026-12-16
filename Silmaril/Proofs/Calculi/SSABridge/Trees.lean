module

public import Silmaril.Proofs.Calculi.SSABridge.TreeValues
public import Silmaril.Calculi.SSABridge.TypedParallel.Defs

public section

namespace Silmaril.Calculi.SSABridge.Parallel.Proofs

open Isotope (BoundCtx)
open Isotope.Semantics Isotope.LetParIter
open Isotope.Parallel (Derivation)
open Isotope.LetParIter.Institution (Expr)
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

variable {Q : Signature S} (E : Encoder I Q) (J : InstructionModel (Ty.denote I.base) Q.Instr I.T)

set_option backward.isDefEq.respectTransparency false in
theorem emit_den
    (hbase : ∀ {Γ A} (a : Typed (original S) Γ A) γ,
      evalWith I J (E.base a).typing (environment I γ) = evaluate I a.typing (environment I γ))
    (hghost : ∀ {Γ A} (g : Ghost I Γ A) (a : Typed Q Γ A), E.ghost g = some a →
      ∀ γ, evalWith I J a.typing (environment I γ) = packTree I (g.tree I γ))
    (t : SSA.Ref.RTm I Γ L P) {c : Typed Q (P.ext Γ) L.erase} (h : E.emit t = some c) :
    ∀ γ, evalWith I J c.typing (environment I γ) = packTree I (source I t γ) := by
  have hvalue {Γ A} (v : SSA.Tm S .pure Γ A) (γ : I.env Γ) :
      evalWith I J (E.value v).typing (environment I γ) = Tree.ret (pack I (I.val v γ)) :=
    (hbase _ _).trans (evaluate_value I v γ)
  have haction {Γ} (f : S.EOp) (v : SSA.Tm S .pure Γ (S.esrc f)) (γ : I.env Γ) :
      evalWith I J (E.action f v).typing (environment I γ) = packTree I (I.act f (I.val v γ)) := by
    have hv := evaluate_value I v γ
    unfold evaluate at hv
    rw [Encoder.action, hbase, evaluate, eval_op, hv, Tree.ret_bind, eval_imp]
  induction t <;>
    simp only [Encoder.emit, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
      Expr.let₁, Expr.let₂, Expr.case, Expr.par] at h
  case stoup =>
    subst c
    intro γ
    rw [eval_bv, source, SSA.Ref.RTm.den, pack_ret]
    rfl
  case top =>
    subst c
    exact fun γ => γ.2.elim
  case lam t ih => exact ih h
  case abort v =>
    subst c
    exact fun γ => (I.val v γ).elim
  case app t v ih =>
    obtain ⟨zt, ht, rfl⟩ := h
    have hd := ih ht
    intro γ
    rw [eval_inst I J _ _ _ _ (hvalue v γ)]
    exact hd (γ, I.val v γ)
  case let_ v r ih =>
    obtain ⟨zr, hr, rfl⟩ := h
    have hd := ih hr
    intro γ
    rw [eval_let, hvalue, Tree.ret_bind]
    exact hd (γ, I.val v γ)
  case op f v r ih =>
    obtain ⟨zr, hr, rfl⟩ := h
    have hd := ih hr
    intro γ
    rw [eval_let, haction, source, SSA.Ref.RTm.den]
    exact pack_bind I _ _ _ (fun a => hd (γ, a))
  case letpair v r ih =>
    obtain ⟨zr, hr, rfl⟩ := h
    have hd := ih hr
    intro γ
    rw [eval_split, hvalue, Tree.ret_bind, pack_pair I (I.val v γ).1 (I.val v γ).2]
    exact hd ((γ, _), _)
  case case v r s ih ik =>
    obtain ⟨zr, hr, zs, hs, rfl⟩ := h
    have hd := ih hr
    have he := ik hs
    intro γ
    rw [eval_case, hvalue, Tree.ret_bind, source, SSA.Ref.RTm.den]
    cases I.val v γ with
    | inl a => rw [pack_inl]; exact hd (γ, a)
    | inr b => rw [pack_inr]; exact he (γ, b)
  case par r s t ih ik il =>
    obtain ⟨zr, hr, zs, hs, zt, ht, rfl⟩ := h
    have hd := ih hr
    have he := ik hs
    have hf := il ht
    intro γ
    rw [eval_split, eval_par, hd, he, pack_inter]
    refine pack_bind I _ _ _ ?_
    rintro ⟨x, y⟩
    rw [pack_pair]
    exact hf ((γ, x), y)
  case fst M M' t ih =>
    obtain ⟨zt, ht, rfl⟩ := h
    have hd := ih ht
    rintro ⟨γ, a⟩
    refine (eval_inst I J _ _ _ (pack I (A := .sum M.erase M'.erase) (.inl a)) ?_).trans ?_
    · rw [eval_inl, eval_bv, Tree.ret_bind, pack_inl]
      rfl
    · rw [env_cons, eval_under]
      exact hd (γ, .inl a)
  case snd M M' t ih =>
    obtain ⟨zt, ht, rfl⟩ := h
    have hd := ih ht
    rintro ⟨γ, a⟩
    refine (eval_inst I J _ _ _ (pack I (A := .sum M.erase M'.erase) (.inr a)) ?_).trans ?_
    · rw [eval_inr, eval_bv, Tree.ret_bind, pack_inr]
      rfl
    · rw [env_cons, eval_under]
      exact hd (γ, .inr a)
  case pair t u ih ik =>
    obtain ⟨zt, ht, zu, hu, rfl⟩ := h
    have hd := ih ht
    have he := ik hu
    rintro ⟨γ, a⟩
    rw [env_cons, eval_case, eval_bv, Tree.ret_bind, BoundEnv.snoc_zero]
    cases a with
    | inl x => rw [pack_inl, Sum.elim_inl, eval_under]; exact hd (γ, x)
    | inr y => rw [pack_inr, Sum.elim_inr, eval_under]; exact he (γ, y)
  case slet P t u ih ik =>
    obtain ⟨zu, hu, zt, ht, rfl⟩ := h
    have hd := ih ht
    have he := ik hu
    cases P with
    | reg =>
      intro γ
      simp only [bindLabel, Expr.let₁]
      rw [eval_let, he]
      exact pack_bind I _ _ _ (fun a => hd (γ, a))
    | lab =>
      rintro ⟨γ, a⟩
      simp only [bindLabel]
      rw [eval_let, he]
      refine pack_bind I _ _ _ (fun b => ?_)
      rw [env_cons, eval_under]
      exact hd (γ, b)
  case fix L' M s t ih ik =>
    obtain ⟨zt, ht, zs, hs, rfl⟩ := h
    have hd := ih hs
    have he := ik ht
    rintro ⟨γ, a⟩
    rw [eval_let, eval_iter, eval_bv, Tree.ret_bind, env_cons, BoundEnv.snoc_zero]
    have loop := pack_loop I (A := M.erase) (B := L'.erase) (t.den γ)
      (fun x => evalWith I J (Typing.underBinder zt.typing) (((environment I γ).snoc (pack I a)).snoc x))
      a (fun x => (eval_under I J zt.typing _ _ _).trans (he (γ, x)))
    refine (congrArg (fun q => Tree.bind q _) loop).trans ?_
    exact pack_bind I _ _ _ (fun x => (eval_under I J zs.typing _ _ _).trans (hd (γ, x)))
  case inhale A p r ih | exhale A p r ih | observe A p r ih =>
    obtain ⟨_, hg, _, hr, rfl⟩ := h
    intro γ
    rw [eval_let, hghost _ _ hg]
    exact pack_bind I _ _ _ (fun a => ih hr (γ, a))
  case new r ih =>
    obtain ⟨_, hg, _, hr, rfl⟩ := h
    intro γ
    rw [eval_let, hghost _ _ hg]
    refine (pack_bind I _ (fun a => r.den (γ, a)) _ (fun a => ih hr (γ, a))).trans ?_
    simp only [Ghost.tree, Tree.bind_assoc, Tree.ret_bind, source, SSA.Ref.RTm.den]

set_option backward.isDefEq.respectTransparency false in
theorem lower_eq_emit (t : SSA.Ref.RTm I Γ L P) :
    lower t = ((ordinary I).emit t).map Expr.term := by
  induction t <;>
    simp only [Encoder.emit, lower, *, bind, pure, Option.map_bind, Option.bind_map,
      Function.comp_def, Option.map_some, Encoder.value, Encoder.action, ordinary, id_eq] <;> try rfl
  case slet P _ _ _ _ => cases P <;> rfl

theorem ordinary_den (t : SSA.Ref.RTm I Γ L P) {a : Typed (original S) (P.ext Γ) L.erase}
    (h : (ordinary I).emit t = some a) (γ : I.env (P.ext Γ)) :
    evaluate I a.typing (environment I γ) = packTree I (source I t γ) :=
  emit_den I (ordinary I) (instructions I) (fun _ _ => rfl) (fun _ _ hx => by cases hx) t h γ

theorem lower_den (t : SSA.Ref.RTm I Γ L P) {c : Code S (P.ext Γ).length}
    (h : lower t = some c) :
    ∃ d : Derivation (Op S) .nil (context (P.ext Γ)) c (typeCode L.erase),
      ∀ γ, evaluate I d (environment I γ) = packTree I (source I t γ) := by
  rw [lower_eq_emit] at h
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨a.typing, ordinary_den I t ha⟩

end Silmaril.Calculi.SSABridge.Parallel.Proofs
