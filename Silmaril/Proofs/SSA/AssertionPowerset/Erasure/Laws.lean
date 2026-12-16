module

public import Silmaril.SSA.AssertionPowerset.Erasure.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.Spec.Proofs

universe u
variable {H : Type u} [SSA.SepAlg H] {S : SSA.Sig} (C : Spec H S)
    {Γ : SSA.Ctx S} {L : S.LTy} {P : S.CTy} {A : S.Ty}

theorem restore_forget (γ : C.Env Γ) : C.restore (C.forget γ) = γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih γ.1) rfl

theorem forget_restore (γ : C.impl.ctx Γ) : C.forget (C.restore γ) = γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih γ.1) rfl

private theorem var (v : SSA.Var Γ A) (γ : C.Env Γ) :
    C.interp.var v γ = C.impl.var v (C.forget γ) := by
  induction v with
  | z => rfl
  | s _ ih => exact ih γ.1

theorem value {Γ : SSA.Ctx S} {A : S.Ty} (v : SSA.Tm S .pure Γ A) (γ : C.Env Γ) :
    C.interp.interpP v γ = C.impl.interpP v (C.forget γ) := by
  match v with
  | .var x => simp only [SSA.Interp.interpP]; exact var C x γ
  | .unit => rfl
  | .pop f v => simp only [SSA.Interp.interpP]; exact congrArg (fun a => C.impl.pop f a) (value v γ)
  | .pair v w => simp only [SSA.Interp.interpP]; exact Prod.ext (value v γ) (value w γ)
  | .inl v => simp only [SSA.Interp.interpP]; exact congrArg Sum.inl (value v γ)
  | .inr v => simp only [SSA.Interp.interpP]; exact congrArg Sum.inr (value v γ)
  | .let_ v w =>
    simp only [SSA.Interp.interpP]
    change C.interp.interpP w (γ, C.interp.interpP v γ) =
      C.impl.interpP w (C.forget γ, C.impl.interpP v (C.forget γ))
    rw [← value v γ]
    exact value w _
  | .letpair v w =>
    simp only [SSA.Interp.interpP]
    change C.interp.interpP w ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) =
      C.impl.interpP w ((C.forget γ, (C.impl.interpP v (C.forget γ)).1), (C.impl.interpP v (C.forget γ)).2)
    rw [← value v γ]
    exact value w _
  | .case v l r =>
    simp only [SSA.Interp.interpP]
    change Sum.elim (fun a => C.interp.interpP l (γ, a)) (fun b => C.interp.interpP r (γ, b))
      (C.interp.interpP v γ) = Sum.elim (fun a => C.impl.interpP l (C.forget γ, a))
      (fun b => C.impl.interpP r (C.forget γ, b)) (C.impl.interpP v (C.forget γ))
    rw [← value v γ]
    cases C.interp.interpP v γ with
    | inl a => exact value l (γ, a)
    | inr b => exact value r (γ, b)
  | .abort v => exact (C.interp.interpP v γ).elim
termination_by sizeOf v

theorem run_eq_erased (t : SSA.LTm S Γ L P) (γ : C.Env Γ) (x : C.Arg P) :
    C.run t γ x = C.erased t γ x := by
  induction t with
  | stoup => rfl
  | fst _ i => exact i γ (.inl x)
  | snd _ i => exact i γ (.inr x)
  | pair _ _ il ir =>
    cases x with
    | inl a => exact il γ a
    | inr b => exact ir γ b
  | top => exact x.elim
  | lam _ i => exact i (γ, x) .unit
  | app t v i =>
    change C.run t γ (C.interp.interpP v γ) = C.erased t γ (C.impl.interpP v (C.forget γ))
    rw [value C v γ, i]
  | let_ v r i =>
    change C.run r (γ, C.interp.interpP v γ) .unit = C.erased r (γ, C.impl.interpP v (C.forget γ)) .unit
    rw [value C v γ, i]
  | letpair v r i =>
    change C.run r ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) .unit =
      C.erased r ((γ, (C.impl.interpP v (C.forget γ)).1), (C.impl.interpP v (C.forget γ)).2) .unit
    rw [value C v γ, i]
  | abort v => exact (C.interp.interpP v γ).elim
  | case v l r il ir =>
    change Sum.elim (fun a => C.run l (γ, a) .unit) (fun b => C.run r (γ, b) .unit)
      (C.interp.interpP v γ) = Sum.elim (fun a => C.erased l (γ, a) .unit)
      (fun b => C.erased r (γ, b) .unit) (C.impl.interpP v (C.forget γ))
    rw [← value C v γ]
    cases C.interp.interpP v γ with
    | inl a => exact il (γ, a) .unit
    | inr b => exact ir (γ, b) .unit
  | op f v r i =>
    change seq (C.impl.eop f (C.interp.interpP v γ)) (fun a => C.run r (γ, a) .unit) =
      seq (C.impl.eop f (C.impl.interpP v (C.forget γ))) (fun a => C.erased r (γ, a) .unit)
    rw [value C v γ, funext (fun a => i (γ, a) .unit)]
  | fix s t is it =>
    unfold run
    rw [eval_fix]
    change seq (dagger (C.run t γ) x) (C.run s γ) =
      seq ((contMonad H).iter (C.impl.interpL t) (C.forget γ, x)) (C.erased s γ)
    rw [funext (it γ), funext (is γ)]
    exact congrArg (fun r => seq r (C.erased s γ))
      (iter_eq_dagger (C.impl.interpL t) (C.forget γ) x).symm
  | @slet Γ L M P s t is it =>
    unfold run
    rw [eval_slet, it, funext (is γ)]
    cases P <;> rfl

end Silmaril.SSA.AssertionPowerset.Spec.Proofs
