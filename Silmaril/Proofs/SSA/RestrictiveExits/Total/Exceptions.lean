module

public import Silmaril.Proofs.SSA.RestrictiveExits.Total.Step

/-! A rule uses finitely many premises, even in the law case. Thus
exceptions to the comparison can be combined by countable union. -/

@[expose] public section
namespace SSA.TotalTest

open Ref Nom
open scoped ProdAlg

inductive Many (P : Set ℕ → Prop) : Prop
  | intro (D : Set (Set ℕ)) (small : D.Countable) (outside : ∀ x, x ∉ D → P x)

namespace Many
variable {P Q : Set ℕ → Prop}

theorem all (p : ∀ x, P x) : Many P :=
  .intro ∅ Set.countable_empty fun x _ => p x

theorem modus (p : Many P) (k : Many (fun x => P x → Q x)) : Many Q := by
  obtain ⟨D, d, p⟩ := p
  obtain ⟨E, e, k⟩ := k
  exact .intro (D ∪ E) (d.union e) fun x h => k x (fun u => h (.inr u)) (p x (fun u => h (.inl u)))

theorem get (p : Many P) : ∃ x, P x := by
  obtain ⟨D, h, k⟩ := p
  by_contra no
  have eq : D = Set.univ := Set.eq_univ_of_forall fun x => by
    by_contra bad
    exact no ⟨x, k x bad⟩
  rw [eq] at h
  have := Set.countable_univ_iff.mp h
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf
end Many

open Lean Meta Elab Tactic in
/-- Use the finitely many co-countable premises in a constructor case. -/
local elab "gather_exceptions" : tactic => withMainContext do
  for d in ← getLCtx do
    if (← whnf d.type).isAppOf ``Many then
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| refine Many.modus $h ?_))
  evalTactic (← `(tactic| refine Many.all ?_))
  evalTactic (← `(tactic| intros))

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {l : S.LTy} {Sg : Specs I} {E : CEffAlg T}
  {Ax : CAx T} {H : Set ℕ → CJudg T E → Prop}

private theorem manyLaw {b : Bool} {L : LTyR T.parts Γ l} {r s : CTm T Γ l .reg} {P : CAssn T Γ}
    (h : CLaw E Ax (fun j => Many (fun i => H i j)) b L r s P) :
    Many (fun i => CLaw E Ax (H i) b L r s P) := by
  cases h <;> gather_exceptions <;> rule_by_tag SSA.Ref.CLaw <;> assumption

theorem manyStep {j : CJudg T E} {c : CRule}
    (h : CStep Sg E Ax (fun j => Many (fun i => H i j)) c j) :
    Many (fun i => CStep Sg E Ax (H i) c j) := by
  cases h
  case law law ht hr hs =>
    have e := manyLaw (law.mono ht)
    exact hr.modus (hs.modus (e.modus (.all fun _ a s r => .law a (fun _ => id) r s)))
  all_goals gather_exceptions
  all_goals rule_by_tag SSA.Ref.CStep <;> assumption

end SSA.TotalTest
