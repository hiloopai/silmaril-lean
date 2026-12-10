module

public import Silmaril.Logic.HOL.Soundness
public import Silmaril.Logic.Lem.Core.ToHOL.Defs
import Silmaril.Proofs.Logic.Lem.Core.Application

public section

namespace Silmaril.Logic.Lem.Core.ToHOL.Proofs

variable {F : Fragment} {n d : Nat} {Γ : Ctx n d} {a b : Ty n}

private def tag : {k : HOL.Kind} → Family n k → Option (Σ c : TypeCtor, Fin c.numArity → Nat)
  | _, .named c sizes => some ⟨c, sizes⟩
  | _, _ => none

private def head : {k : HOL.Kind} → HOL.Fam (sig F n) k → Option (Σ c : TypeCtor, Fin c.numArity → Nat)
  | _, .tyApp f _ => head f
  | _, .primFam s => tag s
  | _, _ => none

private theorem head_applyArgs (k : Nat) (f : HOL.Fam (sig F n) (HOL4.kind k))
    (xs : Fin k → HOL.Ty (sig F n)) : head (applyArgs k f xs) = head f := by
  induction k with
  | zero => rfl
  | succ k ih => rw [applyArgs, ih]; exact head.eq_1 (HOL4.kind k) .star (xs 0) f

private theorem head_named (c : TypeCtor) (xs : Fin c.numArity → Nat) (as : Fin c.arity → Ty n) :
    head (ty F (.named c xs as)) = some ⟨c, xs⟩ := by
  rw [ty, head_applyArgs]
  exact head.eq_2 (F := F) (n := n) (HOL4.kind c.arity) (Family.named c xs)

theorem named_head_inj {c d : TypeCtor} {xs : Fin c.numArity → Nat} {ys : Fin d.numArity → Nat}
    {as : Fin c.arity → Ty n} {bs : Fin d.arity → Ty n}
    (h : ty F (.named c xs as) = ty F (.named d ys bs)) : c = d ∧ HEq xs ys := by
  have e := congrArg head h
  simp only [head_named, Option.some.injEq, Sigma.mk.injEq] at e
  exact e

theorem kinded (F : Fragment) (a : Ty n) : HOL.Kinded (ty F a) := by
  induction a with
  | named c sizes args ih => exact kinded_applyArgs _ _ (.primFam _) ih
  | param i => exact .primFam _
  | bool => exact .boolTy
  | nat => exact .primFam _
  | list _ ih => exact .tyApp (.primFam _) ih
  | prod _ _ ha hb => exact .tyApp (.tyApp (.primFam _) ha) hb
  | arr _ _ ha hb => exact .arr ha hb

private theorem ctx_push (F : Fragment) (Γ : Ctx n d) (a : Ty n) :
    ctx F (Γ.push a) = HOL.extendBound (ty F a) (ctx F Γ) := by
  funext i
  cases i using Fin.cases <;> rfl

theorem typed {l : Linked F n d} (h : HasType F Γ l a) :
    HOL.HasType (ctx F Γ) (term l) (ty F a) := by
  induction h with
  | var i => exact .bv (kinded _ _) rfl
  | global r => exact .primTm rfl
  | bool b => exact .bool b
  | lam _ ih =>
      rw [ctx_push] at ih
      exact .lam _ (kinded _ _) ih
  | app _ _ hf hx => exact .app hf hx

private theorem cast_apply {A B C D : Type} (ha : A = C) (hb : B = D)
    (hf : (A → B) = (C → D)) (f : A → B) (x : A) :
    cast hf f (cast ha x) = cast hb (f x) := by
  cases ha
  cases hb
  rfl

variable [TypeModel]

private theorem encode_app (F : Fragment) (δ : TyEnv n)
    (f : Val δ (.arr a b)) (x : Val δ a) :
    @HOL.applyValue _ (families F δ) (ty F a) (ty F b)
      (encode F δ (.arr a b) f) (encode F δ a x) = encode F δ b (f x) :=
  cast_apply (denoteTy_ty F δ a).symm (denoteTy_ty F δ b).symm
    (denoteTy_ty F δ (.arr a b)).symm f x

private theorem encode_surj (F : Fragment) (δ : TyEnv n) (a : Ty n)
    (y : @HOL.DenoteTy _ (families F δ) (ty F a)) : ∃ x, encode F δ a x = y :=
  ⟨cast (denoteTy_ty F δ a) y, by simp [encode]⟩

/-- Pointwise agreement survives extension on both sides without rewriting
dependent environments along an equality of contexts. -/
private theorem eval_aux (M : Model F) (δ : TyEnv n)
    (free : @HOL.FreeEnv _ (families F δ)) (t : Term F Γ a) (ρ : Env δ Γ)
    {Δ : HOL.BoundCtx (sig F n) d} (ν : @HOL.BoundEnv _ (families F δ) _ Δ)
    (agree : ∀ i, ∃ h : Δ i = ty F (Γ i), ν i _ h = encode F δ (Γ i) (ρ i)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ Δ free ν
      (term t.erase) (ty F a) (encode F δ a (t.eval M δ ρ)) := by
  letI := families F δ
  letI := primitives M δ
  induction t with
  | var i =>
      obtain ⟨h, e⟩ := agree i
      rw [Term.eval, ← e]
      exact .bv _ _ (kinded _ _) h
  | global r => exact .prim rfl _ _
  | bool b => exact .boolean b
  | @app d Γ a b f x ihf ihx =>
      rw [Term.eval, ← encode_app F δ (f.eval M δ ρ) (x.eval M δ ρ)]
      exact .app (ihf ρ ν agree) (ihx ρ ν agree)
  | @lam d Γ a b body ih =>
      apply HOL.Eval.lam (kinded F a)
      intro y
      obtain ⟨x, rfl⟩ := encode_surj F δ a y
      rw [encode_app]
      apply ih (ρ.push x)
      intro i
      cases i using Fin.cases with
      | zero => exact ⟨rfl, rfl⟩
      | succ i => exact agree i

theorem eval (M : Model F) (δ : TyEnv n)
    (free : @HOL.FreeEnv _ (families F δ)) (t : Term F Γ a) (ρ : Env δ Γ) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F Γ) free (env F δ ρ)
      (term t.erase) (ty F a) (encode F δ a (t.eval M δ ρ)) :=
  eval_aux M δ free t ρ _ (fun _ => ⟨rfl, rfl⟩)

theorem eval_iff (M : Model F) (δ : TyEnv n)
    (free : @HOL.FreeEnv _ (families F δ)) (t : Term F Γ a) (ρ : Env δ Γ)
    (y : @HOL.DenoteTy _ (families F δ) (ty F a)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F Γ) free (env F δ ρ)
      (term t.erase) (ty F a) y ↔ y = encode F δ a (t.eval M δ ρ) := by
  letI := families F δ
  letI := primitives M δ
  have h := eval M δ free t ρ
  exact ⟨fun hy => hy.unique h, fun e => e.symm ▸ h⟩

private theorem env_surj (F : Fragment) (δ : TyEnv n)
    (ν : @HOL.BoundEnv _ (families F δ) _ (ctx F Γ)) :
    ∃ ρ : Env δ Γ, env F δ ρ = ν := by
  refine ⟨fun i => cast (denoteTy_ty F δ (Γ i)) (ν i _ rfl), ?_⟩
  funext i A h
  subst A
  simp [env, encode, ctx]

theorem entails_iff (M : Model F) (δ : TyEnv n)
    (ps : List (Term F Γ .bool)) (q : Term F Γ .bool) :
    @HOL.Entails _ _ (families F δ) (primitives M δ) _ (ctx F Γ)
      (ps.map fun p => term p.erase) (term q.erase) ↔
    ∀ ρ : Env δ Γ, (∀ p ∈ ps, p.eval M δ ρ = true) → q.eval M δ ρ = true := by
  letI := families F δ
  letI := primitives M δ
  constructor
  · intro h ρ hp
    apply Eq.symm
    apply (eval_iff M δ HOL.defaultFreeEnv q ρ true).mp
    apply h
    intro _ hj
    obtain ⟨p, hm, rfl⟩ := List.mem_map.mp hj
    exact (eval_iff M δ HOL.defaultFreeEnv p ρ true).mpr (hp p hm).symm
  · intro h free ν hp
    obtain ⟨ρ, rfl⟩ := env_surj F δ ν
    apply (eval_iff M δ free q ρ true).mpr
    apply Eq.symm
    apply h
    intro p hm
    exact ((eval_iff M δ free p ρ true).mp (hp _ (List.mem_map_of_mem hm))).symm

end Silmaril.Logic.Lem.Core.ToHOL.Proofs
