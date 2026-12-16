module

public import Silmaril.Proofs.SSA.SSAClosurePaths.Fields
public import Silmaril.Proofs.SSA.SSAClosurePaths.Graph
public import Silmaril.SSA.SSAClosurePaths.Source.Defs

/-! The dispatcher tag tests cost two jumps each and generate no primitive calls. -/

public section

namespace SSA.Closure.Paths.Proofs

open Process Source Schema

variable {M : Schema} (I : Runtime M) {Γ : Ctx M.sig} {R : M.T} {Z : Type}

private theorem arm_run {A : Type} (p : Plan I A) (k : A → Process I Z) :
    (arm p).run k = tick (p.run (tick ∘ k)) := by rw [arm, Plan.run, Plan.run_bind]; rfl

theorem body_run (b : Body M R Γ) (γ : I.ctx Γ)
    (k : I.val (.sum R (M.packet M.sites)) → Process I Z) :
    term I b.step γ k = (body I b γ).run (k ∘ outcomes I R) := by
  induction b generalizing k with
  | ret => erw [Body.step, Tm.up, term, term_up_val]; rfl
  | call f a =>
    simp only [Body.step, Tm.up, term]
    erw [term_up_val, term_up_val, I.request_eq]
    rfl
  | abort a => exact (I.model.interpP a.tm γ).elim
  | let_ _ _ i | letpair _ _ i =>
    erw [Body.step, term, term_up_val]
    exact i _ k
  | label _ _ _ i =>
    erw [Body.step, term, Tm.up, term, term_up_val, capture_eval]
    exact i _ k
  | pop _ _ _ i =>
    erw [Body.step, term, Tm.up, term, term_up_val]
    exact i _ k
  | eop _ _ _ i =>
    simp only [Body.step, term]
    erw [term_up_val, body, Plan.run]
    exact congrArg (ask _) (funext (fun y => i (γ, y.val) k))
  | case a _ _ i j =>
    erw [Body.step, term, term_up_val, body, arm_run]
    cases I.model.interpP a.tm γ
    · exact congrArg tick (i _ (tick ∘ k))
    · exact congrArg tick (j _ (tick ∘ k))

private theorem tag_run {l : M.Kind} {E : List M.T} (e : I.val (frame E)) (a : I.val (M.arg l)) :
    ∀ {s : List (M.Kind × List M.T)} (i : At s (l, E))
      (b : ∀ {j F}, At s (j, F) → Body M R (M.arg j :: F)) {Δ : Ctx M.sig} (δ : I.ctx Δ)
      (k : I.val (.sum R (M.packet M.sites)) → Process I Z),
      term I (dispatch s b) (δ, tag i (e, a)) k =
        (select i (body I (b i) (I.locals E e, a))).run (k ∘ outcomes I R)
  | _, .here, b, _, δ, k => by
    simp only [dispatch, term]
    erw [Interp.var_z, tag, select, arm_run]
    exact congrArg tick ((term_unpack I (M.arg l :: E) (b .here).step _ (e, a) (tick ∘ k)).trans
      (body_run I _ _ (tick ∘ k)))
  | _, .there i, b, _, δ, k => by
    simp only [dispatch, term]
    erw [Interp.var_z, tag, select, arm_run]
    exact congrArg tick (tag_run e a i (fun j => b (.there j)) _ (tick ∘ k))

theorem dispatch_run (P : Program M Γ R) {Δ : Ctx M.sig} (δ : I.ctx Δ) (c : Call M I.ground)
    (k : I.val (.sum R (M.packet M.sites)) → Process I Z) :
    term I (dispatch M.sites P.block) (δ, c.encode) k =
      (activate I P c).run (k ∘ outcomes I R) := by
  cases c with
  | enter i e a => exact tag_run I e a i P.block δ k

end SSA.Closure.Paths.Proofs
