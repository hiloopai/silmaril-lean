module

public import Silmaril.Logic.Lem.Inference.Defs
public import Silmaril.Logic.Lem.Inference.Unify.Thms
public import Silmaril.Logic.Lem.Core.Thms
import Silmaril.Proofs.Logic.Lem.Inference.Generalization
import Silmaril.Proofs.Logic.Lem.Inference.Freshness

/-! # Principal rank-one elaborations and unambiguous declarations -/

public section

namespace Silmaril.Logic.Lem.Inference

variable {F : Core.Fragment} {n m d : Nat}

theorem Pattern.decode_subst (p : Pattern n) (μ : Subst (@Head.arity n))
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Pattern.decode δ ρ (p.subst μ) = Pattern.decode δ (fun x => Pattern.decode δ ρ (μ x)) p :=
  Proofs.decode_subst δ ρ μ p

/-- An encoding can mix rigid parameters and fresh metavariables. -/
theorem Pattern.decode_encode {k} (a : Core.Ty k) (params : Fin k → Pattern n)
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Pattern.decode δ ρ (Pattern.encode params a) = a.subst (fun i => Pattern.decode δ ρ (params i)) :=
  Proofs.decode_encode δ ρ params a

theorem Pattern.decode_rigid (a : Core.Ty n) (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Pattern.decode δ ρ (Pattern.encode Pattern.rigid a) = a.subst δ :=
  Proofs.decode_rigid δ ρ a

theorem Pattern.decode_eq_iff (p : Pattern n) (δ : Fin n → Core.Ty m)
    (ρ τ : Nat → Core.Ty m) :
    Pattern.decode δ ρ p = Pattern.decode δ τ p ↔ ∀ x ∈ p.vars, ρ x = τ x :=
  Proofs.decode_eq_iff δ ρ τ p

/-- Instantiating a decoded pattern substitutes in its residual variables. -/
theorem Pattern.decode_instance {k} (p : Pattern 0) (ρ : Nat → Core.Ty m) (σ : Fin m → Core.Ty k) :
    (Pattern.decode Fin.elim0 ρ p).subst σ = Pattern.decode Fin.elim0 (fun x => (ρ x).subst σ) p :=
  Proofs.decode_instance ρ p σ

/-- Quantifying all distinct variables of a closed type pattern loses
no assignments and adds no new types. -/
theorem Pattern.scheme_instances (p : Pattern 0) (a : Core.Ty m) :
    (∃ args, p.scheme.body.subst args = a) ↔ ∃ ρ, Pattern.decode Fin.elim0 ρ p = a :=
  Proofs.scheme_instances p a

theorem Pattern.subst_rigid (a : Core.Ty n) (μ : Subst (@Head.arity n)) :
    (Pattern.encode Pattern.rigid a).subst μ = Pattern.encode Pattern.rigid a :=
  Proofs.subst_rigid μ a

theorem subst_instantiate (s : Core.Scheme) (start : Nat) (args : Fin s.arity → Core.Ty n)
    (μ : Subst (@Head.arity n))
    (h : ∀ i, μ (start + i.val) = Pattern.encode Pattern.rigid (args i)) :
    (instantiate s start).subst μ = Pattern.encode Pattern.rigid (s.body.subst args) := by
  simp only [instantiate, Proofs.subst_encode, Mono.subst, h, Proofs.encode_subst]

theorem decode_instantiate (s : Core.Scheme) (start : Nat)
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    Pattern.decode δ ρ (instantiate s start) = s.body.subst (fun i => ρ (start + i.val)) :=
  Proofs.decode_encode δ ρ _ s.body

theorem instantiate_fresh (s : Core.Scheme) (start : Nat) {x : Nat}
    (hx : x ∈ (instantiate (n := n) s start).vars) : start ≤ x ∧ x < start + s.arity :=
  Proofs.instantiate_fresh s start hx

section Generation

variable (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d)

theorem generate_next_ge : start ≤ (generate Γ start e).next :=
  Proofs.next_ge Γ start e

/-- Starting above the context reserves a disjoint block for the next call. -/
theorem generate_scoped (h : ∀ i x, x ∈ (Γ i).vars → x < start) :
    let g := generate Γ start e
    (∀ x ∈ g.type.vars, x < g.next) ∧
      ∀ c ∈ g.constraints, ∀ x ∈ c.1.vars ++ c.2.vars, x < g.next :=
  Proofs.generate_scoped Γ start e h

theorem generate_forget (ρ : Nat → Core.Ty m) :
    forget ((generate Γ start e).link ρ) = e :=
  Proofs.forget_link Γ start e ρ

/-- Reconstruction depends only on the newly allocated interval. -/
theorem generate_link_congr (ρ τ : Nat → Core.Ty m)
    (h : ∀ x, start ≤ x → x < (generate Γ start e).next → ρ x = τ x) :
    (generate Γ start e).link ρ = (generate Γ start e).link τ :=
  Proofs.link_congr Γ start e ρ τ h

/-- Also applies when solving the generated constraints as part of a larger problem. -/
theorem generate_typed (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m)
    (h : ∀ c ∈ (generate Γ start e).constraints, Pattern.decode δ ρ c.1 = Pattern.decode δ ρ c.2) :
    Core.HasType F (fun i => Pattern.decode δ ρ (Γ i)) ((generate Γ start e).link ρ)
      (Pattern.decode δ ρ (generate Γ start e).type) :=
  Proofs.generated_typed Γ start e δ ρ h

end Generation

variable {Γ : Core.Ctx n d} {e : Expr F d} {expected : Option (Core.Ty n)}
  {p : Result F n d} {a : Core.Ty n}

theorem infer_isSome_iff (Γ : Core.Ctx n d) (e : Expr F d) (expected : Option (Core.Ty n)) :
    (infer Γ e expected).isSome ↔
      ∃ l a, forget l = e ∧ Core.HasType F Γ l a ∧ ∀ b ∈ expected, a = b :=
  Proofs.infer_isSome_iff Γ e expected

/-- Every specialization preserves the input and is well typed, even after
substituting for the enclosing parameters. -/
theorem infer_sound (h : infer Γ e expected = some p)
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    forget (p.link δ ρ) = e ∧
      Core.HasType F (fun i => (Γ i).subst δ) (p.link δ ρ) (Pattern.decode δ ρ p.type) ∧
      ∀ a ∈ expected, p.type = Pattern.encode Pattern.rigid a :=
  Proofs.infer_sound h δ ρ

/-- Exact range of the principal elaboration with the enclosing parameters rigid. -/
theorem infer_principal (h : infer Γ e expected = some p) (l : Core.Linked F n d) (a : Core.Ty n) :
    (forget l = e ∧ Core.HasType F Γ l a ∧ ∀ b ∈ expected, a = b) ↔
      ∃ ρ, p.link Core.Ty.param ρ = l ∧ Pattern.decode Core.Ty.param ρ p.type = a :=
  Proofs.infer_principal h l a

theorem Result.link_eq_iff (h : infer Γ e expected = some p)
    (δ : Fin n → Core.Ty m) (ρ τ : Nat → Core.Ty m) :
    p.link δ ρ = p.link δ τ ↔ ∀ x ∈ p.residuals, ρ x = τ x :=
  Proofs.link_eq_iff h δ ρ τ

theorem unambiguous_iff (h : infer Γ e expected = some p) :
    (∀ a, (∀ b ∈ expected, a = b) → Unambiguous Γ e a) ↔ p.residuals ⊆ p.type.vars :=
  Proofs.unambiguous_iff h

/-- An explicit signature must determine the entire intrinsic term. -/
theorem check_eq_some_iff (t : Core.Term F Γ a) :
    check Γ e a = some t ↔ forget t.erase = e ∧ Unambiguous Γ e a :=
  Proofs.check_iff t

theorem check_isSome_iff (Γ : Core.Ctx n d) (e : Expr F d) (a : Core.Ty n) :
    (check Γ e a).isSome ↔ (∃ t : Core.Term F Γ a, forget t.erase = e) ∧ Unambiguous Γ e a := by
  simp only [Option.isSome_iff_exists, check_eq_some_iff, exists_and_right]

section Closed

variable {body : Expr F 0} {r : Result F 0 0} {decl : Declaration F}

/-- One run in the empty scope describes elaborations in every parameter scope. -/
theorem infer_closed_principal (h : infer Fin.elim0 body = some r)
    (l : Core.Linked F m 0) (a : Core.Ty m) :
    (forget l = body ∧ Core.HasType F Fin.elim0 l a) ↔
      ∃ ρ, r.link Fin.elim0 ρ = l ∧ Pattern.decode Fin.elim0 ρ r.type = a :=
  Proofs.closed_principal h l a

/-- Principality of the result scheme holds even if hidden arguments are ambiguous. -/
theorem scheme_principal (h : infer Fin.elim0 body = some r) (a : Core.Ty m) :
    (∃ t : Core.Term F Fin.elim0 a, forget t.erase = body) ↔ ∃ args, r.type.scheme.body.subst args = a :=
  Proofs.scheme_principal h a

theorem generalize_forget (h : generalize body = some decl) : forget decl.2.erase = body :=
  (Proofs.generalize_spec h).1

theorem generalize_principal (h : generalize body = some decl) (a : Core.Ty m) :
    (∃ t : Core.Term F Fin.elim0 a, forget t.erase = body) ↔ ∃ args, decl.1.body.subst args = a :=
  ((Proofs.generalize_spec h).2 m a).2

theorem generalize_unambiguous (h : generalize body = some decl) (a : Core.Ty m) :
    Unambiguous Fin.elim0 body a :=
  ((Proofs.generalize_spec h).2 m a).1

/-- Every specialization of an admitted declaration checks, and only those do. -/
theorem generalize_check_iff (h : generalize body = some decl) (a : Core.Ty m) :
    (check Fin.elim0 body a).isSome ↔ ∃ args, decl.1.body.subst args = a := by
  rw [check_isSome_iff, generalize_principal h a, and_iff_left (generalize_unambiguous h a)]

/-- Ambiguity, if any, already occurs at a ground type. -/
theorem generalize_isSome_iff (e : Expr F 0) :
    (generalize e).isSome ↔
      (∃ n, ∃ a : Core.Ty n, ∃ t : Core.Term F Fin.elim0 a, forget t.erase = e) ∧
        ∀ a : Core.Ty 0, Unambiguous Fin.elim0 e a :=
  Proofs.generalize_isSome_iff e

end Closed
end Silmaril.Logic.Lem.Inference
