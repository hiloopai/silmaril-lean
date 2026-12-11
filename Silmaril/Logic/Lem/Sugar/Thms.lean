module

public import Silmaril.Logic.Lem.Sugar.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms
public import Silmaril.Logic.Lem.Sugar.Sets.Thms
public import Silmaril.Logic.Lem.Core.ToHOL.Thms
public import Silmaril.Logic.Lem.Inference.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Lower

/-! # Exact results in Core and the induced sorted HOL model -/

public section
namespace Silmaril.Logic.Lem.Sugar.Expr
open Core Pattern Core.ToHOL

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat} {l : Locals n} {b : Ty n}
  (L : Library M) (δ : TyEnv n) (e : Expr M l b) (ρ : Env δ l.ctx)

/-- Equality of the entire value, including order and multiplicity for lists. -/
theorem lower_iff (v : Val δ b) : (e.lower L).eval M δ ρ = v ↔ e.Denotes δ ρ v :=
  Proofs.lower_iff L δ e ρ v

section Do
variable {a m : Ty n} (op : Term F l.ctx (.arr m (.arr (.arr a b) b)))
    (act : Term F l.ctx m) (p : Pat M a) (miss : F.Const arbitraryScheme)
    (rest : Expr M (p.scope l) b)

/-- If bind only observes continuations at matching arguments, then *any*
continuation satisfying the body there gives the lowered value. This
covers a short circuit as well as multiple or repeated observations. -/
theorem bindCase_of_support (k : Val δ a → Val δ b)
    (support : ∀ f g : Val δ a → Val δ b, (∀ x σ, p.Matches δ x l ρ σ → f x = g x) →
      op.eval M δ ρ (act.eval M δ ρ) f = op.eval M δ ρ (act.eval M δ ρ) g)
    (body : ∀ x σ, p.Matches δ x l ρ σ → rest.Denotes δ σ (k x)) :
    ((bindCase op act p miss rest).lower L).eval M δ ρ = op.eval M δ ρ (act.eval M δ ρ) k := by
  apply support
  intro x σ h
  exact (matching_hit L δ p _ _ ρ x σ h).trans ((lower_iff L δ rest σ _).mpr (body x σ h))

/-- At a selected payload (e.g. Maybe.bind on Just), the result on a
match is independent of the interpretation of the missing arm. -/
theorem bindCase_hit (x : Val δ a) (σ : Env δ (p.scope l).ctx) (v : Val δ b)
    (selects : ∀ k, op.eval M δ ρ (act.eval M δ ρ) k = k x)
    (hit : p.Matches δ x l ρ σ) :
    ((bindCase op act p miss rest).lower L).eval M δ ρ = v ↔ rest.Denotes δ σ v := by
  simp only [lower, Term.eval, selects]
  erw [matching_hit L δ p _ _ ρ x σ hit, lower_iff]

/-- On a selected mismatch the result is the supplied value of the
whole monadic result type. No operation on the monad is inserted. -/
theorem bindCase_miss (x : Val δ a)
    (selects : ∀ k, op.eval M δ ρ (act.eval M δ ρ) k = k x)
    (hn : ¬ ∃ σ, p.Matches δ x l ρ σ) :
    ((bindCase op act p miss rest).lower L).eval M δ ρ =
      M arbitraryScheme miss (fun _ => b.denote δ) := by
  simp only [lower, Term.eval, selects]
  exact matching_miss L δ p _ _ ρ x hn

end Do

/-- A restriction on one record field tests its original payload pattern
against the getter at every member of the range. Unmentioned fields
impose no conditions. The payload pattern need not be total. -/
theorem quant_field_iff {a c : Ty n} (u : Bool) (dom : Domain M l.ctx a)
    (f : Field M a c) (p : Pat M c) (k : Expr M (p.scope l) .bool) :
    ((quant u dom (.both (.via f.view p) .wild) k).lower L).eval M δ ρ = true ↔
      if u then ∀ x σ, dom.mem δ ρ x → p.Matches δ (f.get.value M δ x) l ρ σ → k.Denotes δ σ true
      else ∃ x σ, dom.mem δ ρ x ∧ p.Matches δ (f.get.value M δ x) l ρ σ ∧ k.Denotes δ σ true := by
  refine (lower_iff L δ (quant u dom (.both (.via f.view p) .wild) k) ρ true).trans ?_
  simp [Denotes, Pat.Matches, Pattern.Shape.rel, Pat.scope]
  exact ⟨fun h => h.mp rfl, fun h => iff_of_true rfl h⟩

/-- The finite fold implements quantification over the characteristic set.
The comparison domain can use a classical full quantifier. -/
theorem quant_finite_iff {a : Ty n} (u : Bool) (ts : List (Term F l.ctx a))
    (p : Pat M a) (k : Expr M (p.scope l) .bool) (Q : LogicAt M a) (E : EqualityAt M a)
    (v : Val δ .bool) :
    ((quant u (.finite ts) p k).lower L).eval M δ ρ = v ↔
      (quant u (.set Q (L.setLiteral E ts)) p k).Denotes δ ρ v := by
  rw [lower_iff]
  simp only [Denotes, Domain.mem, eval_setLiteral]

/-- Repeated occurrences give the same existential image as set membership,
including when the pattern rejects an element. -/
theorem image_finite_iff {a : Ty n} (ts : List (Term F l.ctx a))
    (p : Pat M a) (k : Expr M (p.scope l) (setTy b)) (Q : LogicAt M a) (E : EqualityAt M a)
    (v : Val δ (setTy b)) :
    ((image (.finite ts) p k).lower L).eval M δ ρ = v ↔
      (image (.set Q (L.setLiteral E ts)) p k).Denotes δ ρ v := by
  rw [lower_iff]
  simp only [Denotes, Domain.mem, eval_setLiteral]

/-- Only unambiguous elaborations can be reconstructed after type erasure. -/
theorem recheck_iff :
    Inference.check l.ctx (Inference.forget (e.lower L).erase) b = some (e.lower L) ↔
      Inference.Unambiguous l.ctx (Inference.forget (e.lower L).erase) b := by
  rw [Inference.check_eq_some_iff]
  simp

theorem hol_eval_iff (free : @HOL.FreeEnv _ (families F δ))
    (z : @HOL.DenoteTy _ (families F δ) (ty F b)) :
    @HOL.Eval _ _ (families F δ) (primitives M δ) _ (ctx F l.ctx) free (env F δ ρ)
      (term (e.lower L).erase) (ty F b) z ↔
        ∃ v, e.Denotes δ ρ v ∧ z = encode F δ b v := by
  simp only [Core.ToHOL.eval_iff, ← lower_iff L δ e ρ, exists_eq_left']

end Silmaril.Logic.Lem.Sugar.Expr
