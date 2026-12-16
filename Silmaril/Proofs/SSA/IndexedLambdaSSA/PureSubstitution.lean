module

public import Silmaril.SSA.IndexedLambdaSSA.Semantics.Defs
public import Silmaril.SSA.IndexedLambdaSSA.Substitution.Thms

/-! # State-preserving substitution through λSSA binders and recursive blocks -/

public section

namespace Silmaril.Proofs.SSA.IndexedLambdaSSA.Substitution

open Silmaril.Isotope
open LambdaSSA.Semantics

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w}
  {instr : Φ → Value α → σ → Value α → σ → Prop} {env dst : Env α}
  {θ : Nat → LambdaSSA.Tm Φ} {s t : σ} {v : Value α} {l : Nat}

private theorem under (h : ∀ i s v t, Tm.Eval instr dst (θ i) s v t ↔ v = env i ∧ t = s)
    (x : Value α) :
    ∀ i s v t, Tm.Eval instr (extend dst x) (LambdaSSA.Tm.liftSubst θ i) s v t ↔
      v = extend env x i ∧ t = s := by
  intro i s v t
  cases i with
  | zero =>
    constructor
    · intro e; cases e; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact .var
  | succ i =>
    exact (Tm.Eval.rename_iff (ρ := Nat.succ) (env' := extend dst x) (fun _ => rfl)).trans (h i s v t)

theorem expr (a : LambdaSSA.Tm Φ)
    (h : ∀ i s v t, Tm.Eval instr dst (θ i) s v t ↔ v = env i ∧ t = s) :
    Tm.Eval instr dst (a.subst θ) s v t ↔ Tm.Eval instr env a s v t := by
  induction a generalizing env dst θ s v t with
  | var i =>
    constructor
    · intro e; obtain ⟨rfl, rfl⟩ := (h i _ _ _).mp e; exact .var
    · intro e; cases e; exact (h i _ _ _).mpr ⟨rfl, rfl⟩
  | op f a ih =>
    constructor
    · intro e; cases e with | op a c => exact .op ((ih h).mp a) c
    · intro e; cases e with | op a c => exact .op ((ih h).mpr a) c
  | unit => constructor <;> intro e <;> cases e <;> exact .unit
  | abort => constructor <;> intro e <;> cases e
  | inl a ih =>
    constructor
    · intro e; cases e with | inl a => exact .inl ((ih h).mp a)
    · intro e; cases e with | inl a => exact .inl ((ih h).mpr a)
  | inr a ih =>
    constructor
    · intro e; cases e with | inr a => exact .inr ((ih h).mp a)
    · intro e; cases e with | inr a => exact .inr ((ih h).mpr a)
  | pair a b ha hb =>
    constructor
    · intro e
      cases e with | pair a b => exact .pair ((ha h).mp a) ((hb h).mp b)
    · intro e
      cases e with | pair a b => exact .pair ((ha h).mpr a) ((hb h).mpr b)
  | let₁ a b ha hb =>
    constructor
    · intro e
      cases e with | let₁ a b => exact .let₁ ((ha h).mp a) ((hb (under h _)).mp b)
    · intro e
      cases e with | let₁ a b => exact .let₁ ((ha h).mpr a) ((hb (under h _)).mpr b)
  | let₂ a b ha hb =>
    constructor
    · intro e
      cases e with | let₂ a b => exact .let₂ ((ha h).mp a) ((hb (under (under h _) _)).mp b)
    · intro e
      cases e with | let₂ a b => exact .let₂ ((ha h).mpr a) ((hb (under (under h _) _)).mpr b)
  | case a l r ha hl hr =>
    constructor
    · intro e
      cases e with
      | case_inl a b => exact .case_inl ((ha h).mp a) ((hl (under h _)).mp b)
      | case_inr a b => exact .case_inr ((ha h).mp a) ((hr (under h _)).mp b)
    · intro e
      cases e with
      | case_inl a b => exact .case_inl ((ha h).mpr a) ((hl (under h _)).mpr b)
      | case_inr a b => exact .case_inr ((ha h).mpr a) ((hr (under h _)).mpr b)

theorem region (a : LambdaSSA.Region Φ)
    (h : ∀ i s v t, Tm.Eval instr dst (θ i) s v t ↔ v = env i ∧ t = s) :
    Region.Eval instr dst (a.substVars θ) s l v t ↔ Region.Eval instr env a s l v t := by
  induction a generalizing env dst θ s l v t with
  | br l a =>
    constructor
    · intro e; cases e with | br x => exact .br ((expr a h).mp x)
    · intro e; cases e with | br x => exact .br ((expr a h).mpr x)
  | let₁ a b hb =>
    constructor
    · intro e
      cases e with | let₁ x y => exact .let₁ ((expr a h).mp x) ((hb (under h _)).mp y)
    · intro e
      cases e with | let₁ x y => exact .let₁ ((expr a h).mpr x) ((hb (under h _)).mpr y)
  | let₂ a b hb =>
    constructor
    · intro e
      cases e with | let₂ x y => exact .let₂ ((expr a h).mp x) ((hb (under (under h _) _)).mp y)
    · intro e
      cases e with | let₂ x y => exact .let₂ ((expr a h).mpr x) ((hb (under (under h _) _)).mpr y)
  | case a l r hl hr =>
    constructor
    · intro e
      cases e with
      | case_inl x y => exact .case_inl ((expr a h).mp x) ((hl (under h _)).mp y)
      | case_inr x y => exact .case_inr ((expr a h).mp x) ((hr (under h _)).mp y)
    · intro e
      cases e with
      | case_inl x y => exact .case_inl ((expr a h).mpr x) ((hl (under h _)).mpr y)
      | case_inr x y => exact .case_inr ((expr a h).mpr x) ((hr (under h _)).mpr y)
  | cfg entry k bs he hb =>
    constructor
    · intro e
      cases e with
      | cfg start follow =>
        exact .cfg ((he h).mp start)
          (follow.map_block (fun j x {_ _ _ _} run => (hb j (under h x)).mp run))
    · intro e
      cases e with
      | cfg start follow =>
        exact .cfg ((he h).mpr start)
          (follow.map_block (fun j x {_ _ _ _} run => (hb j (under h x)).mpr run))

end Silmaril.Proofs.SSA.IndexedLambdaSSA.Substitution
