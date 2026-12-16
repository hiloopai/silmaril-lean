module

public import Silmaril.SSA.FootprintCompleteness.Dispatch.Defs

/- New proofs for Neel Krishnaswami’s ssa-v2, lab-assertions.md §6.4 (C2).
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.FootprintCompleteness

open Nom SepAlg Ref SSA.Std HeapTypicality VectorTypicality
open scoped Pointwise

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig}
open Silmaril.SSA.AssertionCompleteness

variable {l : sig.LTy} {P : Assn (model N) Γ} {L : LTyR (model N) Γ l}
  {r s : RTm (model N) Γ (.arr l.erase) .reg} {d n e m : ℕ}

private theorem pure_body (l : sig.LTy) : heapStraight (body l (Γ := Γ)) := by
  induction l generalizing Γ with
  | arr => trivial
  | top => trivial
  | prod l m ih jh => exact ⟨⟨trivial, ih⟩, trivial, jh⟩

/-- Routing a block produces an actual real loop-free region in C2. -/
theorem Proofs.route_real (h : Block l.erase d n r) :
    ∃ t : Reg sig Γ l, heapStraight t ∧ realize (model N) t = route l r := by
  obtain ⟨t, ht, rfl⟩ := h.real
  exact ⟨.slet (dispatcher l) t, ⟨pure_body l, ht⟩, rfl⟩

private theorem den_body (l : sig.LTy) (γ : (model N).env Γ) (a : (model N).lab l) :
    (realize (model N) (body l)).den (γ, a) = Tree.ret a := by
  induction l generalizing Γ with
  | arr B =>
    change Tree.ret ((model N).val (Γ := B :: Γ) (.var .z) (γ, a)) = _
    simp only [Model.val, Model.var]
  | top => exact a.elim
  | prod l m ih jh =>
    have he : (model N).val (Γ := (.sum l.erase m.erase) :: Γ) (.var .z) (γ, a) = a := by
      simp only [Model.val, Model.var]
    simp only [body, realize, RTm.den, he]
    cases a with
    | inl x =>
      change Tree.bind ((realize (model N) (body l (Γ := .sum l.erase m.erase :: Γ))).den ((γ, Sum.inl x), x)) _ = _
      rw [ih, Tree.ret_bind]
    | inr x =>
      change Tree.bind ((realize (model N) (body m (Γ := .sum l.erase m.erase :: Γ))).den ((γ, Sum.inr x), x)) _ = _
      rw [jh, Tree.ret_bind]

/-- The tagged return and the multi-exit tree are identical, also for
effectful or recursive prefixes. Erasure retains each tag and payload. -/
theorem Proofs.route_den (r : RTm (model N) Γ (.arr l.erase) .reg) (γ : (model N).env Γ) :
    (route l r).den γ = r.den γ := by
  change Tree.bind (r.den γ) (fun a => (realize (model N) (body l)).den (γ, a)) = _
  rw [funext (den_body l γ), Tree.bind_ret]

private theorem typed_body {Sg : Specs (model N)} (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.reg .part L.wk (realize (model N) (body l)) (packed L) Fx.none) := by
  induction l generalizing Γ with
  | arr B =>
    cases L with
    | arr _ U φ =>
      refine .conseq (.app .stoup (.var .z) (Fx.le_none _)) ?_
      rintro ⟨γ, a⟩ w h
      change w ∈ U.sat (γ, (model N).val (Γ := B :: Γ) (.var .z) (γ, a))
      simp only [Model.val, Model.var]
      exact h
  | top => exact .subEffectReg (.abort (.var .z)) (Fx.le_none _)
  | prod l m ih jh =>
    cases L with
    | prod K H =>
      refine .subEffectReg (ε := Fx.none.both Fx.none) ?_ (Fx.le_none _)
      refine .case (𝓔 := effects N) (ε := Fx.none) (ε' := Fx.none) ?_ ?_
      · refine .conseq (.sletReg (.fst .stoup) (ih K.wk)) ?_
        rintro ⟨δ, a⟩ w ⟨h, eq⟩
        change (model N).val (.var .z) δ = Sum.inl a at eq
        simp only [Model.val, Model.var] at eq
        change w ∈ (LTyR.prod K H).at δ.1 δ.2 at h
        change w ∈ K.wk.at δ a
        rw [LTyR.at_wk]
        rw [eq] at h
        exact h
      · refine .conseq (.sletReg (.snd .stoup) (jh H.wk)) ?_
        rintro ⟨δ, a⟩ w ⟨h, eq⟩
        change (model N).val (.var .z) δ = Sum.inr a at eq
        simp only [Model.val, Model.var] at eq
        change w ∈ (LTyR.prod K H).at δ.1 δ.2 at h
        change w ∈ H.wk.at δ a
        rw [LTyR.at_wk]
        rw [eq] at h
        exact h

/-- Derive the dispatcher typing using only the original structural
rules, for any action and equation table. -/
theorem Proofs.typed_dispatcher {Sg : Specs (model N)} (L : LTyR (model N) Γ l) :
    Der Sg (effects N) (.lab .part L (realize (model N) (dispatcher l)) (.arr l.erase (packed L) .none)) := by
  exact .lam (𝓔 := effects N) (ε := Fx.none) (typed_body L)

/-- Stoup-let congruence lifts a tagged equation into a literal
multi-exit derivation without extending the rule table. -/
theorem Proofs.route_der {Sg : Specs (model N)} {φ : Fx}
    (h : Der Sg (effects N) (.eqReg (.arr l.erase (packed L) φ) r s P)) :
    Der Sg (effects N) (.eqReg L (route l r) (route l s) P) := by
  exact .congSletReg (Proofs.typed_dispatcher L).reflLab (.effEq h rfl)

/-- Semantic equivalence in both directions, without a block hypothesis. -/
theorem Proofs.route_eq_iff (L : LTyR (model N) Γ l) (r s : RTm (model N) Γ (.arr l.erase) .reg)
    (P : Assn (model N) Γ) (φ : Fx) :
    EqReg L (route l r) (route l s) P ↔ EqReg (.arr l.erase (packed L) φ) r s P := by
  simp only [EqReg, validReg_none_iff, TypReg, AgreeReg, Proofs.route_den]
  rfl

end SSA.FootprintCompleteness
