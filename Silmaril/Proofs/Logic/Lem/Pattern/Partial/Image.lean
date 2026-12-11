module

public import Silmaril.Logic.Lem.Pattern.Partial.Thms
public import Silmaril.Logic.Lem.Sugar.Thms

public section
namespace Silmaril.Logic.Lem.Pattern.Partial.Proofs
open Core Sugar

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {n : Nat} {l : Locals n} {a b : Ty n} (δ : TyEnv n) (ρ : Env δ l.ctx)
  (dom : Domain M l.ctx a) (p : Pat M a) (Q : EqualityAt M b)
  (g : Term F (p.scope l).ctx .bool) (t : Term F (p.scope l).ctx b)

theorem image (L : Sugar.Library M) (rel : Env δ (p.scope l).ctx → Val δ b → Prop)
    (hit : ∀ x σ, dom.mem δ ρ x → p.Matches δ x l ρ σ → g.eval M δ σ = true →
      ∀ y, t.eval M δ σ = y ↔ rel σ y) (y : Val δ b) :
    ((Expr.image dom p (.guard g (.set Q [t]) (.set Q []))).lower L).eval M δ ρ y = true ↔
      ∃ x σ, dom.mem δ ρ x ∧ p.Matches δ x l ρ σ ∧ g.eval M δ σ = true ∧ rel σ y := by
  let tail := Expr.guard g (.set Q [t]) (.set Q [])
  let e := Expr.image dom p tail
  have law := (e.lower_iff L δ ρ _).mp rfl
  rw [show _ ↔ _ from law y]
  constructor
  · rintro ⟨x, σ, s, hx, hp, hs, hy⟩
    by_cases hg : g.eval M δ σ = true
    · simp only [tail, Expr.Denotes, hg, ↓reduceIte, List.mem_singleton, exists_eq_left] at hs
      exact ⟨x, σ, hx, hp, hg, (hit x σ hx hp hg y).mp ((hs y).mp hy)⟩
    · simp only [tail, Expr.Denotes, hg, List.not_mem_nil, false_and, exists_false] at hs
      exact ((hs y).mp hy).elim
  · rintro ⟨x, σ, hx, hp, hg, hr⟩
    have hs := (tail.lower_iff L δ σ _).mp rfl
    refine ⟨x, σ, _, hx, hp, hs, ?_⟩
    simp only [tail, Expr.Denotes, hg, ↓reduceIte, List.mem_singleton, exists_eq_left] at hs
    exact (hs y).mpr ((hit x σ hx hp hg y).mpr hr)

theorem fold {α β : Type} (xs : List α) (f : α → Option β) (proj : α → β)
    (ok : ∀ x ∈ xs, ∀ y, f x = some y → proj x = y) (init : Set β) (y : β) :
    y ∈ xs.foldl (fun s x => if (f x).isSome then insert (proj x) s else s) init ↔
      y ∈ init ∨ ∃ x ∈ xs, f x = some y := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih (fun a ha => ok a (.tail _ ha))]
    cases h : f x with
    | none => simp [h]
    | some b => simp [ok x (.head _) b h, h, eq_comm, or_left_comm, or_assoc]

end Silmaril.Logic.Lem.Pattern.Partial.Proofs
