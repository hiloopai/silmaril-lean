module

public import Silmaril.Logic.Lem.Sugar.Operators.Defs
public import Silmaril.Logic.Lem.Pattern.Thms

import Silmaril.Proofs.Logic.Lem.Sugar.Operators

/-! # Meaning of the generated operators -/

public section
namespace Silmaril.Logic.Lem.Sugar
open Core Pattern

variable {T : TypeModel} {F : Fragment} {M : Model F} {n d : Nat} {Γ : Ctx n d}
  {a b : Ty n} {l : Locals n} (L : Library M) (δ : TyEnv n) (ρ : Env δ Γ)

theorem eval_branch (p : Term F Γ .bool) (yes no : Term F Γ b) :
    (branch L.data p yes no).eval M δ ρ =
      if (show Bool from p.eval M δ ρ) then yes.eval M δ ρ else no.eval M δ ρ :=
  Proofs.eval_branch L δ ρ p yes no

theorem eval_neg (p : Term F Γ .bool) :
    (L.neg p).eval M δ ρ = true ↔ ¬ p.eval M δ ρ = true :=
  Proofs.eval_neg L δ ρ p

theorem eval_binary (op : Connective) (p q : Bool) :
    (L.binary op).eval M δ ρ p q = true ↔ op.holds (p = true) (q = true) :=
  Proofs.eval_binary L δ ρ op p q

theorem eval_literal (ts : List (Term F Γ a)) :
    (L.literal a ts).eval M δ ρ = ts.map (fun t => t.eval M δ ρ) :=
  Proofs.eval_literal L δ ρ ts

theorem eval_concatMap (xs : Term F Γ (.list a)) (k : Term F Γ (.arr a (.list b))) :
    (L.concatMap xs k).eval M δ ρ = List.flatMap (k.eval M δ ρ) (xs.eval M δ ρ) :=
  Proofs.eval_concatMap L δ ρ xs k

theorem eval_all (Q : Full M) (p : Val δ a → Bool) :
    (Q.all a).eval M δ ρ p = true ↔ ∀ x, p x = true :=
  Proofs.eval_all δ ρ Q p

theorem eval_singleton (Q : EqualityAt M a) (t : Term F Γ a) (x : Val δ a) :
    (L.singleton Q t).eval M δ ρ x = true ↔ t.eval M δ ρ = x :=
  Proofs.eval_singleton L δ ρ Q t x

theorem eval_every (dom : Domain M Γ a) (p : Val δ a → Bool) :
    (dom.every L).eval M δ ρ p = true ↔ ∀ x, dom.mem δ ρ x → p x = true :=
  Proofs.eval_every L δ ρ dom p

theorem eval_someWhere (dom : Domain M Γ a) (p : Val δ a → Bool) :
    (dom.someWhere L).eval M δ ρ p = true ↔ ∃ x, dom.mem δ ρ x ∧ p x = true :=
  Proofs.eval_someWhere L δ ρ dom p

/-- The ambient carrier's point need not belong to a restricted domain. -/
theorem eval_someWhere_const (dom : Domain M Γ a) (v : Bool) :
    (dom.someWhere L).eval M δ ρ (fun _ => v) = true ↔ (∃ x, dom.mem δ ρ x) ∧ v = true :=
  (eval_someWhere L δ ρ dom _).trans
    ⟨fun ⟨x, hx, h⟩ => ⟨⟨x, hx⟩, h⟩, fun ⟨⟨x, hx⟩, h⟩ => ⟨x, hx, h⟩⟩

theorem eval_someWhere_unbounded_const (Q : LogicAt M a) (v : Bool) :
    ((Domain.unbounded Q).someWhere L).eval M δ ρ (fun _ => v) = true ↔ v = true :=
  (eval_someWhere_const L δ ρ (.unbounded Q) v).trans
    ⟨And.right, fun h => ⟨⟨(a.denote δ).point, trivial⟩, h⟩⟩

theorem eval_union (dom : Domain M Γ a) (k : Term F Γ (.arr a (setTy b))) (y : Val δ b) :
    (dom.union L k).eval M δ ρ y = true ↔ ∃ x, dom.mem δ ρ x ∧ k.eval M δ ρ x y = true :=
  Proofs.eval_union L δ ρ dom k y

theorem eval_setLiteral (Q : EqualityAt M a) (ts : List (Term F Γ a)) (y : Val δ a) :
    (L.setLiteral Q ts).eval M δ ρ y = true ↔ ∃ t ∈ ts, t.eval M δ ρ = y :=
  Proofs.eval_setLiteral L δ ρ Q ts y

variable [O : @Observations T]

/-- The curried body can come from another model on the same carriers.
Only the pattern's selectors and introduction relation use the original model. -/
theorem apply_closure {N : Model F} (p : Pat M a) (u : Term F Γ a) (f : Term F Γ (p.arrows b))
    (t : Term F (p.scope l).ctx b) (γ : Env δ l.ctx) (σ : Env δ (p.scope l).ctx)
    (hm : p.Matches δ (u.eval M δ ρ) l γ σ) (hf : f.eval M δ ρ = (p.close l t).eval N δ γ) :
    (p.feed u f).eval M δ ρ = t.eval N δ σ :=
  Proofs.apply_closure δ ρ p u f t γ σ hm hf

theorem matching_hit (p : Pat M a) (t : Term F (p.scope l).ctx b)
    (miss : Option (Term F l.ctx b)) (γ : Env δ l.ctx) (x : Val δ a)
    (σ : Env δ (p.scope l).ctx) (h : p.Matches δ x l γ σ) :
    (L.matching p t miss).eval M δ γ x = t.eval M δ σ :=
  Proofs.matching_hit L δ p t miss γ x σ h

theorem matching_miss (p : Pat M a) (t : Term F (p.scope l).ctx b)
    (no : Term F l.ctx b) (γ : Env δ l.ctx) (x : Val δ a)
    (h : ¬ ∃ σ, p.Matches δ x l γ σ) :
    (L.matching p t (some no)).eval M δ γ x = no.eval M δ γ :=
  Proofs.matching_miss L δ p t no γ x h

end Silmaril.Logic.Lem.Sugar
