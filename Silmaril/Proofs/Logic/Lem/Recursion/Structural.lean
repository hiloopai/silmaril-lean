module

public import Silmaril.Logic.Lem.Recursion.Structural.Defs

public section

namespace Silmaril.Logic.Lem.Recursion.Proofs

open Core

variable [TypeModel] {n k d : Nat} {F : Fragment} {S : Signature n k} {Γ : Ctx n d} {a b : Ty n}
  (M : Model F) (δ : TyEnv n)

private def Bounded (small : Fin d → Bool) (ρ : Env δ Γ) (bound : Nat) : Prop :=
  ∀ i, small i = true → argSize δ (Γ i) (ρ i) < bound

private theorem smallerArg_sound (t : Term F Γ a) {small : Fin d → Bool} {ρ : Env δ Γ}
    {bound : Nat} (hb : Bounded δ small ρ bound) (h : smallerArg small t = true) :
    argSize δ a (t.eval M δ ρ) < bound := by
  cases t <;> simp [smallerArg] at h
  exact hb _ h

private theorem structural_body (t : Body F S Γ b) (small : Fin d → Bool) (ρ : Env δ Γ)
    {bound : Nat} (hb : Bounded δ small ρ bound) (h : t.structural small = true) :
    t.calls M (fun x => rank x < bound) ρ := by
  induction t with
  | ret t => trivial
  | branch p yes no hy hn =>
    simp only [Body.structural, Bool.and_eq_true] at h
    simp only [Body.calls]
    split
    · exact hy small ρ hb h.1
    · exact hn small ρ hb h.2
  | call i arg next ih =>
    simp only [Body.structural, Bool.and_eq_true] at h
    refine ⟨smallerArg_sound M δ arg hb h.1, fun v => ih _ _ ?_ h.2⟩
    exact Fin.cases (by simp) (fun i hi => hb i hi)

private theorem structural_rules (r : Rules F S a b) (x : Val δ a) (h : r.structural = true) :
    (r.select δ x).body.calls M (fun y => rank y < argSize δ a x) (r.select δ x).env := by
  cases r with
  | plain t =>
    exact structural_body M δ t _ _ (fun _ h => Bool.noConfusion h) h
  | nat z s =>
    simp only [Rules.structural, Bool.and_eq_true] at h
    cases x with
    | zero => exact structural_body M δ z _ _ (fun i => i.elim0) h.1
    | succ j =>
      refine structural_body M δ s _ _ ?_ h.2
      exact Fin.cases (fun _ => Nat.lt_succ_self j) (fun i => i.elim0)
  | list z c =>
    simp only [Rules.structural, Bool.and_eq_true] at h
    cases x with
    | nil => exact structural_body M δ z _ _ (fun i => i.elim0) h.1
    | cons x xs =>
      refine structural_body M δ c _ _ ?_ h.2
      exact Fin.cases (fun _ => Nat.lt_succ_self xs.length) (by simp)

theorem structural_decreases (g : Group F S) (h : g.structural = true) :
    g.Decreases M (fun x y : Key S δ => rank x < rank y) :=
  fun x => structural_rules M δ _ x.2 (of_decide_eq_true h x.1)

private theorem calls_of (t : Body F S Γ b) (ρ : Env δ Γ) {P Q : Key S δ → Prop}
    (h : t.calls M P ρ) (imp : ∀ y, y.1 ∈ t.callees → P y → Q y) : t.calls M Q ρ := by
  induction t with
  | ret => trivial
  | branch cond yes no hy hn =>
    simp only [Body.calls] at h ⊢
    split at h <;> simp only [*, ↓reduceIte]
    · exact hy ρ h fun y m => imp y (List.mem_append_left _ m)
    · exact hn ρ h fun y m => imp y (List.mem_append_right _ m)
  | call j arg next ih =>
    exact ⟨imp _ (.head _) h.1, fun v => ih _ (h.2 v) fun y m => imp y (.tail _ m)⟩

omit [TypeModel] in
private theorem priority_le (i : Fin k) (r : Rules F S a b) : r.priority i ≤ k := by
  cases r <;> simp [Rules.priority]
  exact i.isLt

variable (g : Group F S)

private theorem ranked_rules (i : Fin k) (r : Rules F S a b) (x : Val δ a)
    (h : (r.structural || r.forwards g i) = true) :
    (r.select δ x).body.calls M
      (fun y => g.height y < (k + 1) * argSize δ a x + r.priority i) (r.select δ x).env := by
  rcases Bool.or_eq_true_iff.mp h with dec | same
  · apply calls_of M δ _ _ (structural_rules M δ r x dec)
    intro y _ hy
    have hp : g.priority y.1 ≤ k := priority_le y.1 (g.rules y.1)
    have hm := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt hy)
    rw [Nat.mul_succ] at hm
    unfold Group.height
    omega
  · cases r with
    | nat | list => contradiction
    | plain t =>
      simp only [Rules.forwards, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at same
      let ρ := (emptyEnv δ).push x
      have hb : Bounded δ (fun _ => true) ρ (argSize δ a x + 1) :=
        Fin.cases (fun _ => Nat.lt_succ_self _) (fun j => j.elim0)
      apply calls_of M δ t ρ (structural_body M δ t _ ρ hb same.1)
      intro y m hy
      have hp := same.2 y.1 m
      have hm := Nat.mul_le_mul_left (k + 1) (Nat.lt_succ_iff.mp hy)
      exact Nat.add_lt_add_of_le_of_lt hm hp

theorem ranked_decreases (h : g.ranked = true) :
    g.Decreases M (fun x y : Key S δ => g.height x < g.height y) :=
  fun x => ranked_rules M δ g x.1 (g.rules x.1) x.2 (of_decide_eq_true h x.1)

end Silmaril.Logic.Lem.Recursion.Proofs
