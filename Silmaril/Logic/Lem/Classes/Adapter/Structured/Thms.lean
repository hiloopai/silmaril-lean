module

public import Silmaril.Logic.Lem.Classes.Adapter.Structured.Defs
import Silmaril.Proofs.Logic.Lem.Classes.Adapter.Structured

/-! # Specialization of a solved pattern and body -/

public section
namespace Silmaril.Logic.Lem.Classes.Adapter.Structured
open Core
open Pattern.Linker.Constraints (context)
variable {F : Fragment} {p : Problem F} (s : Solved p) {m : Nat}

/-- The plain scheme specializes to exactly the arrows obtained by
interpreting unifiers of the joint pattern and body equations. -/
theorem Solved.instances (a : Ty m) :
    (∃ args, s.scheme.body.subst args = a) ↔
      ∃ μ ρ, Inference.Solves μ p.equations ∧ Inference.Pattern.decode Fin.elim0 ρ (p.arrow.subst μ) = a :=
  Proofs.instances s a

/-- Every assignment to residual variables satisfies the pattern
equations and types the original open inference tree. -/
theorem Solved.typed (ρ : Nat → Ty m) :
    let τ := Inference.Pattern.decode Fin.elim0 (s.assign ρ)
    let l := p.generated.link (s.assign ρ)
    (∀ c ∈ p.shape.equations, τ c.1 = τ c.2) ∧ Inference.forget l = p.body ∧
      HasType (source F) (fun i => τ (context p.locals i)) l (τ p.generated.type) :=
  Proofs.typed s ρ

/-- Agreement on the full arrow forces identical lambda domains and
global type arguments throughout the recovered body. -/
theorem Solved.determines (ρ τ : Nat → Ty m)
    (eq : Inference.Pattern.decode Fin.elim0 ρ (p.arrow.subst s.subst) =
      Inference.Pattern.decode Fin.elim0 τ (p.arrow.subst s.subst)) :
    p.generated.link (s.assign ρ) = p.generated.link (s.assign τ) :=
  Proofs.determines s ρ τ eq

/-- Core recovery at the generalized signature preserves every symbol. -/
theorem Solved.term_exists :
    ∃ t, s.term = some t ∧ Inference.forget t.erase = p.body :=
  Proofs.term s

/-- For the recovered body and this ordered table the residual
requirements are necessary and sufficient for dictionary translation.
Installation checks grouping, coverage and the original surface body separately. -/
theorem infer_exact {B : Backend F} {q : Qualified} (h : infer B p = some q) :
    ∃ (s : Solved p) (t : Term (source F) s.ctx (s.decode p.generated.type)) (needs : List (Requirement s.scheme.arity)),
      q = ⟨s.scheme, needs⟩ ∧ t.erase = p.generated.link s.args ∧
        ∀ (k : Nat) (Δ : Ctx s.scheme.arity k) (r : Indreln.Binders.Ren s.ctx Δ) (b : Bindings Δ),
          (∃ u, Translates B.data B.instances r b t u) ↔ ∀ g ∈ needs, (b g).isSome :=
  Proofs.exact_needs h

end Silmaril.Logic.Lem.Classes.Adapter.Structured
