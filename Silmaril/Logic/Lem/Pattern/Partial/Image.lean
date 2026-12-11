module

public import Silmaril.Logic.Lem.Pattern.Partial.Thms
public import Silmaril.Logic.Lem.Sugar.Thms
import Silmaril.Proofs.Logic.Lem.Pattern.Partial.Image

/-! # Projections need only be defined on the guarded part of the domain -/

public section
namespace Silmaril.Logic.Lem.Pattern.Partial
open Core Sugar

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a b : Ty n} (δ : TyEnv n) (ρ : Env δ l.ctx)
  (dom : Domain M l.ctx a) (p : Pat M a) (Q : EqualityAt M b)
  (g : Term F (p.scope l).ctx .bool) (t : Term F (p.scope l).ctx b)

/-- This is the singleton and empty set form used by `Sugar.Source.QueryOf.set`.
Any two projections satisfying the same relation on the visited inputs
give the same image. No condition is imposed at any other environment. -/
theorem guardedImage (L : Sugar.Library M) (rel : Env δ (p.scope l).ctx → Val δ b → Prop)
    (hit : ∀ x σ, dom.mem δ ρ x → p.Matches δ x l ρ σ → g.eval M δ σ = true →
      ∀ y, t.eval M δ σ = y ↔ rel σ y) (y : Val δ b) :
    ((Expr.image dom p (.guard g (.set Q [t]) (.set Q []))).lower L).eval M δ ρ y = true ↔
      ∃ x σ, dom.mem δ ρ x ∧ p.Matches δ x l ρ σ ∧ g.eval M δ σ = true ∧ rel σ y :=
  Proofs.image δ ρ dom p Q g t L rel hit y

/-- A proof that the guard implies a match replaces global row coverage. -/
theorem guardedMatch (L : Sugar.Library M) {c : Ty n} (u : Term F (p.scope l).ctx c)
    (cs : List (Clause M (p.scope l) c b)) (d : Env δ (p.scope l).ctx → Val δ b)
    (law : ∀ σ, Returns δ σ (u.eval M δ σ) cs (d σ) (t.eval M δ σ))
    (safe : ∀ x σ, dom.mem δ ρ x → p.Matches δ x l ρ σ → g.eval M δ σ = true →
      ∃ row ∈ cs, ∃ τ, row.pat.Matches δ (u.eval M δ σ) (p.scope l) σ τ) (y : Val δ b) :
    ((Expr.image dom p (.guard g (.set Q [t]) (.set Q []))).lower L).eval M δ ρ y = true ↔
      ∃ x σ, dom.mem δ ρ x ∧ p.Matches δ x l ρ σ ∧ g.eval M δ σ = true ∧
        ∃ i, First δ σ (u.eval M δ σ) cs i y :=
  guardedImage δ ρ dom p Q g t L _ (fun x σ hx hp hg _ => (law σ).onDomain (safe x σ hx hp hg)) y

/-- Finite insertion fold with an arbitrary completion of the payload selector.
Order and duplicate occurrences disappear from the membership criterion. -/
theorem optionFold {α β : Type} (xs : List α) (f : α → Option β) (proj : α → β)
    (ok : ∀ x ∈ xs, ∀ y, f x = some y → proj x = y) (init : Set β) (y : β) :
    y ∈ xs.foldl (fun s x => if (f x).isSome then insert (proj x) s else s) init ↔
      y ∈ init ∨ ∃ x ∈ xs, f x = some y :=
  Proofs.fold xs f proj ok init y

end Silmaril.Logic.Lem.Pattern.Partial
