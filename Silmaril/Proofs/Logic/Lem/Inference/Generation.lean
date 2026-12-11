module

public import Silmaril.Proofs.Logic.Lem.Inference.Patterns

/-! # From solved constraints to linked Core expressions -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

open Pattern

variable {F : Core.Fragment} {n m d : Nat}

theorem next_ge (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d) :
    start ≤ (generate Γ start e).next := by
  induction e generalizing start with
  | var | bool | global => simp [generate]
  | lam body ih => exact Nat.le_trans (Nat.le_succ _) (ih _ _)
  | app fn arg hf hu => exact Nat.le_trans (Nat.le_succ _) (Nat.le_trans (hf _ _) (hu _ _))

theorem forget_link (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d) (ρ : Nat → Core.Ty m) :
    forget ((generate Γ start e).link ρ) = e := by
  induction e generalizing start <;> simp only [generate, forget, *]

theorem link_congr (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d) (ρ τ : Nat → Core.Ty m)
    (h : ∀ x, start ≤ x → x < (generate Γ start e).next → ρ x = τ x) :
    (generate Γ start e).link ρ = (generate Γ start e).link τ := by
  induction e generalizing start with
  | var | bool => rfl
  | @global d s c =>
    have he : (fun i : Fin s.arity => ρ (start + i.val)) = (fun i => τ (start + i.val)) := by
      funext i
      exact h _ (by omega) (by simp [generate])
    simp only [generate, he]
  | lam body ih =>
    let Δ : Fin _ → Pattern n := Fin.cases (.var start) Γ
    have hb := next_ge Δ (start + 1) body
    change ∀ x, start ≤ x → x < (generate Δ (start + 1) body).next → _ at h
    simp only [generate]
    exact congr (congrArg Core.Linked.lam (h start (by omega) (by omega)))
      (ih Δ _ (fun x hl hu => h x (by omega) hu))
  | app fn arg hf hu =>
    let mid := (generate Γ (start + 1) fn).next
    have hb : start + 1 ≤ mid := next_ge Γ _ fn
    have he := next_ge Γ mid arg
    change ∀ x, start ≤ x → x < (generate Γ mid arg).next → _ at h
    simp only [generate]
    exact congr (congrArg Core.Linked.app
      (hf Γ (start + 1) (fun x hl hm => h x (by omega) (Nat.lt_of_lt_of_le hm he))))
      (hu Γ mid (fun x hm hh => h x (by omega) hh))

theorem generated_typed (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d)
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m)
    (h : ∀ c ∈ (generate Γ start e).constraints, decode δ ρ c.1 = decode δ ρ c.2) :
    Core.HasType F (fun i => decode δ ρ (Γ i)) ((generate Γ start e).link ρ)
      (decode δ ρ (generate Γ start e).type) := by
  induction e generalizing start with
  | var i => exact .var i
  | bool b => exact .bool b
  | global sym =>
    simp only [generate, Core.nominalArgs_eq, instantiate, decode_encode]
    exact .global _
  | lam body ih =>
    have hp : (fun i => decode δ ρ (Fin.cases (.var start) Γ i)) =
        Core.Ctx.push (fun i => decode δ ρ (Γ i)) (ρ start) := by
      funext i
      cases i using Fin.cases <;> rfl
    have hb := ih (Fin.cases (.var start) Γ) (start + 1) h
    rw [hp] at hb
    exact .lam hb
  | app fn arg hf hu =>
    simp only [generate, List.forall_mem_cons, List.forall_mem_append, decode_arrow] at h
    have ht := hf Γ (start + 1) h.2.1
    rw [h.1] at ht
    exact .app ht (hu Γ _ h.2.2)

theorem problem_iff (g : Generated F n d) (expected : Option (Core.Ty n))
    (σ : Subst (@Head.arity n)) :
    Solves σ (g.problem expected) ↔ Solves σ g.constraints ∧
      ∀ a ∈ expected, g.type.subst σ = encode rigid a := by
  cases expected <;> simp only [Generated.problem, Solves, List.forall_mem_cons, subst_rigid] <;>
    simp [and_comm]

theorem infer_sound {Γ : Core.Ctx n d} {e : Expr F d} {expected : Option (Core.Ty n)}
    {p : Result F n d} (h : infer Γ e expected = some p)
    (δ : Fin n → Core.Ty m) (ρ : Nat → Core.Ty m) :
    forget (p.link δ ρ) = e ∧
      Core.HasType F (fun i => (Γ i).subst δ) (p.link δ ρ) (decode δ ρ p.type) ∧
      ∀ a ∈ expected, p.type = encode rigid a := by
  simp only [infer, Option.map_eq_some_iff] at h
  obtain ⟨μ, hs, rfl⟩ := h
  obtain ⟨hc, ha⟩ := (problem_iff _ _ μ).mp (solve_sound hs)
  refine ⟨forget_link _ _ _ _, ?_, ha⟩
  have ht := generated_typed (fun i => encode rigid (Γ i)) 0 e δ (fun x => decode δ ρ (μ x))
    (fun c hm => by rw [← decode_subst, ← decode_subst, hc c hm])
  simpa only [decode_rigid, Result.link, Result.type, decode_subst] using ht

end Silmaril.Logic.Lem.Inference.Proofs
