module

public import Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder

open Silmaril.Logic.Isabelle.Logics.LK0 (Expr DescriptionModel Model Holds Ops ops)
open Silmaril.Logic.Isabelle.Logics.LK0.FirstOrder

variable {k : ℕ} (M : DescriptionModel) (ρ : Fin k → M.base.carrier) (x : M.base.carrier)

private theorem holds_shift (s : Seq k) :
    Holds (Expr.interpret M (Fin.cons x ρ)) (shiftSeq s) = Holds (Expr.interpret M ρ) s := by
  simp [Holds, shiftSeq, shiftSide, Expr.interpret_shift]

private theorem fact_shift (a : Fact k) :
    a.shift.interpret M (Fin.cons x ρ) = a.interpret M ρ := by
  cases a <;> simp [Fact.shift, Fact.interpret, holds_shift, Expr.interpret_shift]

private theorem hyps_shift (γ : List (Fact k)) :
    (∀ p ∈ γ.map Fact.shift, p.interpret M (Fin.cons x ρ)) ↔ ∀ p ∈ γ, p.interpret M ρ := by
  simp [fact_shift]

private theorem some_append {F : Type} {v : F → Prop} (a b : List F) :
    (∃ p ∈ a ++ b, v p) ↔ (∃ p ∈ a, v p) ∨ (∃ p ∈ b, v p) := by
  simp only [List.mem_append, or_and_right, exists_or]

private theorem some_cons {F : Type} {v : F → Prop} (a : F) (b : List F) :
    (∃ p ∈ a :: b, v p) ↔ v a ∨ (∃ p ∈ b, v p) := by simp

theorem sound_descriptions : system.LocallySound valid := by
  intro M r ps c hs hp
  cases hs <;>
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      valid, seq, claim] at hp ⊢ <;> intro ρ hg
  case prop γ r ps c h =>
    rw [List.forall_mem_map] at hp
    exact Silmaril.Logic.Isabelle.Logics.LK0.step_sound (Expr.interpretation_classical M ρ) h
      (fun s hm => hp s hm ρ hg)
  case allR γ h e p f =>
    have hx := fun x => hp (Fin.cons x ρ) ((hyps_shift M ρ x γ).mpr hg)
    simp only [Fact.interpret, Holds, some_append, some_cons] at hx ⊢
    simp [shiftSide, Expr.interpret_shift, Expr.interpret] at hx ⊢
    grind
  case exL γ h p g e =>
    have hx := fun x => hp (Fin.cons x ρ) ((hyps_shift M ρ x γ).mpr hg)
    simp only [Fact.interpret, Holds, List.forall_mem_append, List.forall_mem_cons] at hx ⊢
    simp [shiftSide, Expr.interpret_shift, Expr.interpret] at hx ⊢
    grind
  case allL γ h p g e a =>
    specialize hp ρ hg
    simp only [Fact.interpret, Holds, List.forall_mem_append, List.forall_mem_cons,
      Expr.interpret, Expr.interpret_inst] at hp ⊢
    exact fun ⟨hh, ha, hg⟩ => hp ⟨⟨hh, ha _, hg⟩, ha, by simp⟩
  case exR =>
    specialize hp ρ hg
    simp only [Fact.interpret, Holds, some_append, some_cons,
      Expr.interpret, Expr.interpret_inst] at hp ⊢
    grind
  case refl γ h e a f => exact fun _ => ⟨.eq a a, by simp, rfl⟩
  case subst =>
    specialize hp ρ hg
    simp only [Fact.interpret, Holds, List.forall_mem_append, List.forall_mem_cons] at hp ⊢
    simp [instSide, Expr.interpret_inst, Expr.interpret] at hp ⊢
    grind
  case the γ h e p a f =>
    have h₁ := hp.1 ρ hg
    have h₂ := fun x => hp.2 (Fin.cons x ρ) ((hyps_shift M ρ x γ).mpr hg)
    simp only [Fact.interpret, Holds, some_append, some_cons, List.forall_mem_append,
      List.forall_mem_cons] at h₁ h₂ ⊢
    simp [shiftSide, Expr.interpret_inst, Expr.interpret_shift, Expr.interpret] at h₁ h₂ ⊢
    intro hh
    by_cases he : ∃ q ∈ e, q.interpret M ρ
    · exact Or.inl he
    by_cases hf : ∃ q ∈ f, q.interpret M ρ
    · exact Or.inr (Or.inr hf)
    right
    left
    apply Expr.select_spec M (fun x => p.interpret M (Fin.cons x ρ))
    exact ⟨a.interpret M ρ, by grind, by grind⟩
  case hyp γ p h => exact hg p h
  case weaken γ δ p h => exact hp ρ (fun q hq => hg q (h hq))
  case metaCut => exact hp.2 ρ ⟨hp.1 ρ hg, hg⟩
  case shift γ p =>
    rw [← Fin.cons_self_tail ρ, fact_shift]
    apply hp
    rw [← Fin.cons_self_tail ρ] at hg
    exact (hyps_shift ..).mp hg
  case theCong γ p q =>
    exact congrArg M.select (funext fun x =>
      hp (Fin.cons x ρ) ((hyps_shift M ρ x γ).mpr hg))
  case seqRefl => rfl
  case seqSym => exact (hp ρ hg).symm
  case seqUse => exact Eq.mp (hp.1 ρ hg) (hp.2 ρ hg)
  all_goals
    specialize hp ρ hg
    simp [Fact.interpret, Holds, Ops.iff, ops, Expr.interpret] at hp ⊢
    grind

theorem locallySound : system.LocallySound sat :=
  fun M => sound_descriptions (DescriptionModel.fixed M)

private theorem fixed_hyps_shift (M : Model) (ρ : Fin k → M.carrier) (x : M.carrier)
    (γ : List (Fact k)) :
    (∀ p ∈ γ.map Fact.shift, p.holds M (Fin.cons x ρ)) ↔ ∀ p ∈ γ, p.holds M ρ :=
  hyps_shift (DescriptionModel.fixed M) ρ x γ

private theorem available_shift (A : Set Model) (γ : List (Fact k)) :
    available A (γ.map Fact.shift) ↔ available A γ := by
  constructor
  · intro h M hm ρ
    let a := Classical.choice M.nonempty
    exact (fixed_hyps_shift M ρ a γ).mp (h M hm (Fin.cons a ρ))
  · intro h M hm ρ
    rw [← Fin.cons_self_tail ρ, fixed_hyps_shift]
    exact h M hm _

private theorem premises {A r ps c} (h : Step r ps c)
    (hp : ∀ p ∈ ps, globalSat A p) (hc : available A c.hyps) :
    ∀ p ∈ ps, available A p.hyps := by
  cases h <;>
    simp only [List.forall_mem_map, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, seq, claim, available_shift] at hc ⊢
  case prop => exact fun _ _ => hc
  case weaken γ δ p sub => exact fun M hm ρ a ha => hc M hm ρ a (sub ha)
  case metaCut γ p q =>
    have h := hp (claim γ p) (.head _) hc
    exact ⟨hc, fun M hm ρ => List.forall_mem_cons.mpr ⟨h M hm ρ, hc M hm ρ⟩⟩
  all_goals first | exact hc | exact ⟨hc, hc⟩

theorem globalSound : system.LocallySound globalSat := by
  intro A r ps c hr hp hc M hm ρ
  have hs : ∀ p ∈ ps, sat M p :=
    fun p h ρ _ => hp p h (premises hr hp hc p h) M hm ρ
  exact locallySound M r ps c hr hs ρ (hc M hm ρ)

end Silmaril.Proofs.Logic.Isabelle.Logics.LK0.FirstOrder
