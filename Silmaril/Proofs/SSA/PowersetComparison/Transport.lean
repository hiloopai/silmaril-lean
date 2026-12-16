module

public import Silmaril.SSA.PowersetComparison.Transport.Defs

/-! New change-of-model proofs for Neel Krishnaswami's powerset calculus.
The pure-value induction follows AssertionPowerset.Erasure. -/

public section

namespace Silmaril.SSA.PowersetComparison.Proofs

open _root_.SSA AssertionPowerset

variable {S : Sig} {H : Type} [SepAlg H] {C : Spec H S} (a : Actions C)
  {Γ Δ : Ctx S} {A : S.Ty} {L : S.LTy} {P : S.CTy}
  {U : Set H} {Q : Post H (C.Exit L)} {fr : Bool} {p q : C.Point L}

private theorem var (v : SSA.Var Γ A) (γ : C.Env Γ) :
    C.interp.var v γ = (replace C a).interp.var v (env a γ) := by
  induction v with
  | z => rfl
  | s _ ih => exact ih γ.1

theorem value {Γ : SSA.Ctx S} {A : S.Ty} (v : SSA.Tm S .pure Γ A) (γ : C.Env Γ) :
    C.interp.interpP v γ = (replace C a).interp.interpP v (env a γ) := by
  match v with
  | .var x => simp only [SSA.Interp.interpP]; exact var a x γ
  | .unit => rfl
  | .pop f v => simp only [SSA.Interp.interpP]; exact congrArg (fun a => C.impl.pop f a) (value v γ)
  | .pair v w => simp only [SSA.Interp.interpP]; exact Prod.ext (value v γ) (value w γ)
  | .inl v => simp only [SSA.Interp.interpP]; exact congrArg Sum.inl (value v γ)
  | .inr v => simp only [SSA.Interp.interpP]; exact congrArg Sum.inr (value v γ)
  | .let_ v w =>
    simp only [SSA.Interp.interpP]
    change C.interp.interpP w (γ, C.interp.interpP v γ) =
      (replace C a).interp.interpP w (env a γ, (replace C a).interp.interpP v (env a γ))
    rw [← value v γ]
    exact value w _
  | .letpair v w =>
    simp only [SSA.Interp.interpP]
    change C.interp.interpP w ((γ, (C.interp.interpP v γ).1), (C.interp.interpP v γ).2) =
      (replace C a).interp.interpP w ((env a γ, ((replace C a).interp.interpP v (env a γ)).1), ((replace C a).interp.interpP v (env a γ)).2)
    rw [← value v γ]
    exact value w _
  | .case v l r =>
    simp only [SSA.Interp.interpP]
    change Sum.elim (fun a => C.interp.interpP l (γ, a)) (fun b => C.interp.interpP r (γ, b))
      (C.interp.interpP v γ) = Sum.elim (fun x => (replace C a).interp.interpP l (env a γ, x))
      (fun b => (replace C a).interp.interpP r (env a γ, b)) ((replace C a).interp.interpP v (env a γ))
    rw [← value v γ]
    cases C.interp.interpP v γ with
    | inl a => exact value l (γ, a)
    | inr b => exact value r (γ, b)
  | .abort v => exact (C.interp.interpP v γ).elim
termination_by sizeOf v

private theorem ren (ρ : Ren Γ Δ) (γ : C.Env Δ) :
    env a (C.interp.ren ρ γ) = (replace C a).interp.ren ρ (env a γ) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih _) (var a (ρ .z) γ)

private theorem subst (σ : Subst Γ Δ) (γ : C.Env Δ) :
    env a (C.interp.subst σ γ) = (replace C a).interp.subst σ (env a γ) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact Prod.ext (ih _) (value a (σ .z) γ)

theorem step (h : Spec.Step p q) : Spec.Step (point a p) (point a q) := by
  cases h with
  | plain d => exact .plain d
  | ren ρ t => simp only [point, ren]; exact .ren ρ t
  | subst σ t => simp only [point, subst]; exact .subst σ t
  | fst t => exact .fst t
  | snd t => exact .snd t
  | left t s => exact .left t s
  | right t s => exact .right t s
  | lam t => exact .lam t
  | app t v => rw [value a v]; exact .app t v
  | let_ v t => rw [value a v]; exact .let_ v t
  | letpair v t => rw [value a v]; exact .letpair v t
  | caseL v l r h => exact .caseL v l r ((value a v _).symm.trans h)
  | caseR v l r h => exact .caseR v l r ((value a v _).symm.trans h)

/-- Typings see the contracts, never the implementations. -/
theorem derive {t : LTm S Γ L P} {γ : C.Env Γ} {x : C.Arg P} (h : C.Der fr t γ x U Q) :
    (replace C a).Der fr t (env a γ) x U Q := by
  induction h with
  | stoup => exact .stoup
  | fst _ i => exact .fst i
  | snd _ i => exact .snd i
  | left _ i => exact .left i
  | right _ i => exact .right i
  | lam _ i => exact .lam i
  | fix K I _ _ i j => exact .fix (C := replace C a) K I i j
  | app _ i => rw [value a] at i; exact .app i
  | let_ _ i => rw [value a] at i; exact .let_ i
  | letpair _ i => rw [value a] at i; exact .letpair i
  | caseL h _ i => rw [value a] at h; exact .caseL h i
  | caseR h _ i => rw [value a] at h; exact .caseR h i
  | op e F _ i =>
    revert e
    rw [value a]
    exact fun e _ i => .op (C := replace C a) e F i
  | slet K _ _ i j => exact .slet K i j
  | frame F h _ i => exact .frame F h i
  | conseq _ h k i => exact .conseq i h k
  | cover _ i => exact .cover i

/-- Without extensionality, derivations including simulation use only the
pure part, contracts and signature equations. -/
theorem change_model {G : C.Schemas} (h : C.EqDer G false fr p q U Q) :
    (replace C a).EqDer (transport a G) false fr (point a p) (point a q) U Q := by
  induction h with
  | refl d => exact .refl (derive a d)
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | step h d => exact .step (step a h) (derive a d)
  | schema h k d e => exact .schema ⟨_, _, h, rfl, rfl⟩ k (derive a d) (derive a e)
  | op e F h _ i =>
    rw [value a, value a] at h
    revert e
    rw [value a]
    exact fun e _ i => .op (C := replace C a) e F h i
  | slet K _ _ i j => exact .slet K i j
  | fix K I _ _ i j => exact .fix (C := replace C a) K I i j
  | sim K I J s t d h _ i =>
    exact .sim (C := replace C a) K I J (fun y => derive a (s y)) (fun x => derive a (t x))
      (fun y => derive a (d y)) (fun x => derive a (h x)) i
  | conseq _ h k i => exact .conseq i h k
  | cover _ i => exact .cover i
  | frame F h _ i => exact .frame F h i
  | test h => cases h

end Silmaril.SSA.PowersetComparison.Proofs
