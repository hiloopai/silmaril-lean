module

public import Silmaril.Logic.Lem.Sugar.Defs
public import Silmaril.Logic.Lem.Sugar.Operators.Thms
public import Silmaril.Logic.Lem.Sugar.Sets.Thms

public section
namespace Silmaril.Logic.Lem.Sugar.Proofs
open Core Pattern

private theorem truth {b c : Bool} {P : Prop} (h : b = true ↔ P) :
    b = c ↔ (c = true ↔ P) := by
  rw [← h]
  cases b <;> cases c <;> decide

private theorem extensional {α : Type} {s t : α → Bool} {P : α → Prop}
    (h : ∀ x, s x = true ↔ P x) : s = t ↔ ∀ x, t x = true ↔ P x := by
  rw [funext_iff]
  exact forall_congr' fun x => truth (h x)

private theorem segments {α β : Type} {step : α → List β → Prop} (k : α → List β)
    (h : ∀ x ys, k x = ys ↔ step x ys) (xs : List α) (zs : List β) :
    xs.flatMap k = zs ↔ Segments step xs zs := by
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .nil
    | cons x xs ih => rw [List.flatMap_cons]; exact .cons ((h x _).mp rfl) ih
  · intro e
    induction e with
    | nil => rfl
    | cons h' _ ih => rw [List.flatMap_cons, (h _ _).mpr h', ih]

variable {T : TypeModel} [O : @Observations T] {F : Fragment} {M : Model F} {n : Nat}
  {l : Locals n} {a b : Ty n} (L : Library M) (δ : TyEnv n)

theorem lower_iff (e : Expr M l b) (ρ : Env δ l.ctx) (v : Val δ b) :
    (e.lower L).eval M δ ρ = v ↔ e.Denotes δ ρ v := by
  induction e with
  | core t => rfl
  | neg t => exact truth (eval_neg L δ ρ t)
  | binary op p q => exact truth (eval_binary L δ ρ op (p.eval M δ ρ) (q.eval M δ ρ))
  | list ts => simp only [Expr.lower, Expr.Denotes, eval_literal]; rfl
  | empty a => exact eq_comm.trans funext_iff
  | set Q ts => exact extensional (eval_setLiteral L δ ρ Q ts)
  | box k inner ih => exact (k.write_iff δ ρ _ v).trans (ih ρ _)
  | guard g yes no iy in' =>
    simp only [Expr.lower, Expr.Denotes, eval_branch]
    split <;> first | exact iy ρ v | exact in' ρ v
  | @collect l a b xs p rest ih =>
    simp only [Expr.lower, Expr.Denotes, eval_concatMap]
    apply segments
    intro x ys
    by_cases hit : ∃ σ, p.Matches δ x l ρ σ
    · obtain ⟨σ, hm⟩ := hit
      erw [matching_hit L δ p _ _ ρ x σ hm, ih]
      constructor
      · exact fun he => .inl ⟨σ, hm, he⟩
      · rintro (⟨τ, ht, he⟩ | ⟨hn, _⟩)
        · cases p.matches_unique δ x ρ ht hm; exact he
        · exact (hn ⟨σ, hm⟩).elim
    · erw [matching_miss L δ p _ _ ρ x hit, eval_literal]
      exact ⟨fun e => .inr ⟨hit, e.symm⟩,
        fun h => h.elim (fun ⟨σ, hm, _⟩ => (hit ⟨σ, hm⟩).elim) (fun k => k.2.symm)⟩
  | @image l a b dom p rest ih =>
    apply extensional
    intro y
    erw [Expr.lower, eval_union]
    constructor
    · rintro ⟨x, hd, hy⟩
      by_cases hit : ∃ σ, p.Matches δ x l ρ σ
      · obtain ⟨σ, hm⟩ := hit
        erw [matching_hit L δ p _ _ ρ x σ hm] at hy
        exact ⟨x, σ, _, hd, hm, (ih σ _).mp rfl, hy⟩
      · erw [matching_miss L δ p _ _ ρ x hit] at hy
        cases hy
    · rintro ⟨x, σ, s, hd, hm, he, hy⟩
      refine ⟨x, hd, ?_⟩
      erw [matching_hit L δ p _ _ ρ x σ hm, (ih σ _).mpr he]
      exact hy
  | @quant l a u dom p rest ih =>
    apply truth
    cases u with
    | true =>
      simp only [Expr.lower, ↓reduceIte, Term.eval]
      erw [eval_every]
      constructor
      · intro h x σ hx hm
        exact (ih σ true).mp ((matching_hit L δ p _ _ ρ x σ hm).symm.trans (h x hx))
      · intro h x hx
        by_cases hit : ∃ σ, p.Matches δ x l ρ σ
        · obtain ⟨σ, hm⟩ := hit
          exact (matching_hit L δ p _ _ ρ x σ hm).trans ((ih σ true).mpr (h x σ hx hm))
        · exact matching_miss L δ p _ _ ρ x hit
    | false =>
      simp only [Expr.lower, Bool.false_eq_true, ↓reduceIte, Term.eval]
      erw [eval_someWhere]
      constructor
      · rintro ⟨x, hx, he⟩
        by_cases hit : ∃ σ, p.Matches δ x l ρ σ
        · obtain ⟨σ, hm⟩ := hit
          erw [matching_hit L δ p _ _ ρ x σ hm] at he
          exact ⟨x, σ, hx, hm, (ih σ true).mp he⟩
        · erw [matching_miss L δ p _ _ ρ x hit] at he
          cases he
      · rintro ⟨x, σ, hx, hm, he⟩
        exact ⟨x, hx, (matching_hit L δ p _ _ ρ x σ hm).trans ((ih σ true).mpr he)⟩
  | bind op action p total rest ih =>
    let k := (L.matching p (rest.lower L) none).eval M δ ρ
    constructor
    · intro h
      exact ⟨k, fun x σ hm => (ih σ _).mp (matching_hit L δ p _ _ ρ x σ hm).symm, h⟩
    · rintro ⟨k', hk, he⟩
      have eq : k = k' := by
        funext x
        obtain ⟨σ, hm⟩ := p.matches_of_irrefutable δ x ρ total
        exact (matching_hit L δ p _ _ ρ x σ hm).trans ((ih σ _).mpr (hk x σ hm))
      exact (congrArg (op.eval M δ ρ (action.eval M δ ρ)) eq).trans he
  | @bindCase l a m r op action p miss rest ih =>
    let no := arbitrary (Γ := l.ctx) miss r
    let k := (L.matching p (rest.lower L) (some no)).eval M δ ρ
    constructor
    · intro h
      exact ⟨k, fun x σ hm => (ih σ _).mp (matching_hit L δ p _ _ ρ x σ hm).symm,
        fun x hn => matching_miss L δ p _ no ρ x hn, h⟩
    · rintro ⟨k', hk, hn, he⟩
      have eq : k = k' := by
        funext x
        by_cases hit : ∃ σ, p.Matches δ x l ρ σ
        · obtain ⟨σ, hm⟩ := hit
          exact (matching_hit L δ p _ _ ρ x σ hm).trans ((ih σ _).mpr (hk x σ hm))
        · exact (matching_miss L δ p _ no ρ x hit).trans (hn x hit).symm
      exact (congrArg (op.eval M δ ρ (action.eval M δ ρ)) eq).trans he

end Silmaril.Logic.Lem.Sugar.Proofs
