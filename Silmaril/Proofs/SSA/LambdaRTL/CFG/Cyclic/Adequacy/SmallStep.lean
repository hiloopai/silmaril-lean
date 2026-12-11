module

public import Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Defs
import Silmaril.SSA.LambdaRTL.CFG.Lexical.Thms

public section
namespace Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Proofs

open Silmaril.Elgot

universe u
variable {V K F α R : Type u} {M : Type u → Type u}
  [DecidableEq V] [Monad M] [LawfulMonad M] [Iterate M] [LawfulElgotMonad M]
  (m : Model F M α)

section StraightLine

variable (ret : Transfer V K α → R)

private abbrev inner := iter (tick m (Sum.inl ∘ ret))

private theorem one (c : Cursor V K F α) :
    inner m ret c = ((request m c).ask >>= fun a =>
      Sum.elim (pure ∘ ret) (inner m ret) ((request m c).next a)) := by
  unfold inner
  rw [congrFun (LawfulElgotMonad.fixpoint _) c, tick, bind_map_left]
  apply bind_congr
  intro a
  simp only [Function.comp_apply]
  cases (request m c).next a <;> rfl

private theorem term (t : Term V K F) (σ : V → α) :
    inner m ret (.exec (.term t, σ)) = t.exec m (fun k v τ => pure (ret (k, v, τ))) σ := by
  induction t generalizing σ with
  | br k v =>
    rw [one]
    exact pure_bind _ _
  | case o x l y r il ir =>
    rw [one, Term.exec, bind_assoc]
    apply bind_congr
    intro a
    change inner m ret (.split a σ x l y r) = _
    rw [one]
    apply bind_congr
    intro p
    cases p with
    | inl v => exact il _
    | inr v => exact ir _

private theorem body (b : Body V K F) (σ : V → α) :
    inner m ret (.exec (b, σ)) = b.exec m (fun k v τ => pure (ret (k, v, τ))) σ := by
  induction b generalizing σ with
  | term t => exact term m ret t σ
  | let1 x o b ih =>
    rw [one, Body.exec]
    exact bind_congr fun _ => ih _
  | let2 x y o b ih =>
    rw [one, Body.exec, bind_assoc]
    apply bind_congr
    intro a
    change inner m ret (.unpack a σ x y b) = _
    rw [one]
    exact bind_congr fun _ => ih _

end StraightLine

/-- Mark every block boundary, iterate within blocks, and then remove
the marks by codiagonal. Uniformity only compares block entry cursors. -/
private theorem group [DecidableEq K] (route : Transfer V K α → R ⊕ Call V K F α)
    (f : Call V K F α → M (R ⊕ Call V K F α))
    (hf : ∀ a, f a = a.1.exec m (fun k v σ => pure (route (k, v, σ))) a.2)
    (a : Call V K F α) :
    iter (tick m (resume route)) (.exec a) = iter f a := by
  let g := tick m (Sum.inl ∘ resume route)
  have flat : flattenBody g = tick m (resume route) := by
    funext c
    change (tick m (Sum.inl ∘ resume route) c >>= liftPure Silmaril.Elgot.flatten) = _
    rw [tick, bind_map_left, tick, ← bind_pure_comp]
    apply bind_congr
    intro x
    simp only [Function.comp_apply]
    cases (request m c).next x <;> rfl
  have comm : f >=> liftPure (Sum.map id Cursor.exec) = liftPure Cursor.exec >=> iter g := by
    funext c
    change (f c >>= liftPure (Sum.map id Cursor.exec)) = (pure (.exec c) >>= iter g)
    rw [pure_bind, hf]
    change _ = inner m (resume route) (.exec (c.1, c.2))
    rw [body, Body.exec_eq_evalRTL, Body.exec_eq_evalRTL, bind_assoc]
    simp only [pure_bind, liftPure, resume, Function.comp_apply]
  have h := congrFun (LawfulElgotMonad.uniformity f (iter g) Cursor.exec comm) a
  rw [LawfulElgotMonad.codiagonal, flat] at h
  exact (h.trans (pure_bind _ _)).symm

variable [DecidableEq K] (bs : List (K × Block V K F)) (a : Call V K F α)

theorem rtl (π : Transfer V K α → R) :
    iter (tick m (resume (mutable bs π))) (.exec a) = iter (rtlOutputs m bs π) a := by
  apply group
  intro c
  rw [Body.exec_eq_evalRTL, rtlOutputs, rtlSystem]
  simp only [mutable, Function.comp_apply, ← bind_pure_comp, bind_assoc, pure_bind]

theorem ssa (ρ : V → α) :
    iter (tick m (resume (lexical bs ρ))) (.exec a) = iter (ssaSystem m bs ρ) a := by
  apply group
  intro c
  rw [ssaSystem, ← Body.evalJump_eq_evalSSA, Body.evalJump, Body.exec_eq_evalRTL, Body.exec_eq_evalRTL]
  simp only [lexical, Function.comp_apply, obs, map_bind, map_pure]

theorem projected (π : Transfer V K α → R) :
    iter (rtlOutputs m bs π) a = π <$> iter (rtlSystem m bs) a := by
  have eq : rtlOutputs m bs π = mapReturn (rtlSystem m bs) (pure ∘ π) := by
    funext c
    unfold rtlOutputs mapReturn
    rw [← bind_pure_comp]
    apply bind_congr
    intro x
    cases x <;> simp
  rw [eq, ← LawfulElgotMonad.naturality]
  exact bind_pure_comp _ _

end Silmaril.SSA.LambdaRTL.CFG.Cyclic.Adequacy.SmallStep.Proofs
