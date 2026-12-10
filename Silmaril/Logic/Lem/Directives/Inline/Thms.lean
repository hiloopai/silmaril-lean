module

public import Silmaril.Logic.Lem.Directives.Inline.Defs
import Silmaril.Proofs.Logic.Lem.Directives.Inline.Evaluation
import Silmaril.Proofs.Logic.Lem.Directives.Inline.Instantiation

/-! # Interpretation of generated Lem Core terms under arbitrary binders -/

public section
namespace Silmaril.Logic.Lem.Directives.Inline
open Core

variable {F G : Fragment} {T : TypeModel} {m n d k : Nat} {Γ : Ctx n d} {Δ : Ctx n k}
  {a b : Ty n} (M : Model F) (δ : TyEnv n)

theorem eval_subst (t : Term F Γ a) (s : Sub F Γ Δ) (ρ : Env δ Δ) :
    (subst s t).eval M δ ρ = t.eval M δ (fun i => (s i).eval M δ ρ) :=
  Proofs.eval_subst M δ t s ρ

theorem eval_apply (f : Term F Γ (.arr a b)) (x : Term F Γ a) (ρ : Env δ Γ) :
    (apply f x).eval M δ ρ = f.eval M δ ρ (x.eval M δ ρ) :=
  Proofs.eval_apply M δ f x ρ

/-- Adding trailing binders and applying the function to them
preserves its value, even in an open context. -/
theorem eval_eta (t : Term F Γ a) (ρ : Env δ Γ) :
    (eta t).eval M δ ρ = t.eval M δ ρ :=
  Proofs.eval_eta M δ t ρ

/-- Agreement of the two environments is pointwise across the carrier casts
induced by type substitution. -/
theorem eval_instantiate {Θ : Ctx m d} (η : TyEnv m) (σ : Fin n → Ty m)
    (t : Term F Γ a) (h : InstCtx σ Γ Θ)
    (ρ : Env η Θ) (xs : Env (fun i => (σ i).denote η) Γ) (e : ∀ i, HEq (ρ i) (xs i)) :
    HEq ((instantiate σ h t).eval M η ρ) (t.eval M (fun i => (σ i).denote η) xs) :=
  Proofs.eval_instantiate M η σ t h ρ xs e

theorem eval_expand {rep : Templates F G n} {N : Model G}
    (h : Represents rep M N) (t : Term F Γ a) (ρ : Env δ Γ) :
    (expand rep t).eval N δ ρ = t.eval M δ ρ :=
  Proofs.eval_expand M δ h t ρ

theorem represents_definitions (defs : Definitions F G) :
    Represents (definitions (n := n) defs) (defs.extend M) M :=
  Proofs.represents_definitions M defs

/-- The model-extension case requires no representation hypothesis. -/
theorem eval_definitions (defs : Definitions F G) (t : Term (F.sum G) Γ a) (ρ : Env δ Γ) :
    (expand (definitions defs) t).eval M δ ρ = t.eval (defs.extend M) δ ρ :=
  eval_expand (defs.extend M) δ (represents_definitions M defs) t ρ

theorem represents_rules (rules : Rules F) (h : rules.Agrees M) :
    Represents (rules.templates (n := n)) M M :=
  Proofs.represents_rules M rules h

theorem eval_rules (rules : Rules F) (h : rules.Agrees M) (t : Term F Γ a) (ρ : Env δ Γ) :
    (expand rules.templates t).eval M δ ρ = t.eval M δ ρ :=
  eval_expand M δ (represents_rules M rules h) t ρ

end Silmaril.Logic.Lem.Directives.Inline
