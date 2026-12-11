module

public import Silmaril.Proofs.Logic.Lem.Inference.Generation

/-! # Freshness of the generator for use in larger constraint problems -/

public section

namespace Silmaril.Logic.Lem.Inference.Proofs

variable {n m d : Nat} {F : Core.Fragment}

private def Within (P : Nat → Prop) (a : Pattern n) := ∀ x ∈ a.vars, P x

private theorem within_con {P : Nat → Prop} {h : Head n} {ts : Fin h.arity → Pattern n}
    (hs : ∀ i, Within P (ts i)) : Within P (.con h ts) := by
  intro x hx
  obtain ⟨i, hi⟩ := Mono.mem_vars_con.mp hx
  exact hs i x hi

private theorem within_arrow {P : Nat → Prop} {a b : Pattern n}
    (ha : Within P a) (hb : Within P b) : Within P (Pattern.arrow a b) := by
  apply within_con
  intro i
  cases i using Fin.cases
  · exact ha
  · exact hb

private theorem within_encode {P : Nat → Prop} (a : Core.Ty m) (f : Fin m → Pattern n)
    (h : ∀ i, Within P (f i)) : Within P (Pattern.encode f a) := by
  induction a with
  | param i => exact h i
  | bool | nat => exact within_con fun i => Fin.elim0 i
  | list a ih => exact within_con fun _ => ih
  | prod a b ha hb =>
    apply within_con
    intro i
    cases i using Fin.cases
    · exact ha
    · exact hb
  | arr a b ha hb => exact within_arrow ha hb
  | named c sizes args ih => exact within_con ih

theorem instantiate_fresh (s : Core.Scheme) (start : Nat) {x : Nat}
    (hx : x ∈ (instantiate (n := n) s start).vars) : start ≤ x ∧ x < start + s.arity := by
  have h := within_encode (P := fun x => start ≤ x ∧ x < start + s.arity) s.body
    (fun i => Mono.var (arity := @Head.arity n) (start + i.val)) (by simp [Within, Mono.vars])
  exact h x hx

private theorem within_generate (P : Nat → Prop) (Γ : Fin d → Pattern n) (start : Nat)
    (e : Expr F d) (hc : ∀ i, Within P (Γ i))
    (hf : ∀ x, start ≤ x → x < (generate Γ start e).next → P x) :
    let g := generate Γ start e
    Within P g.type ∧ ∀ c ∈ g.constraints, Within P c.1 ∧ Within P c.2 := by
  induction e generalizing start with
  | var i => exact ⟨hc i, by simp [generate]⟩
  | bool b => exact ⟨within_con fun i => Fin.elim0 i, by simp [generate]⟩
  | @global d s c =>
    refine ⟨fun x hx => ?_, by simp [generate]⟩
    obtain ⟨hl, hu⟩ := instantiate_fresh s start hx
    exact hf x hl hu
  | lam body ih =>
    let Δ : Fin _ → Pattern n := Fin.cases (.var start) Γ
    have ha : Within P (Mono.var start : Pattern n) := by
      simp only [Within, Mono.vars, List.forall_mem_singleton]
      exact hf start (by omega) (next_ge Δ _ body)
    have ht := ih Δ (start + 1) (Fin.cases ha hc) (fun x hl hu => hf x (by omega) hu)
    exact ⟨within_arrow ha ht.1, ht.2⟩
  | app fn arg it iu =>
    let mid := (generate Γ (start + 1) fn).next
    have hb : start < mid := next_ge Γ _ fn
    have he := next_ge Γ mid arg
    have ha : Within P (Mono.var start : Pattern n) := by
      simp only [Within, Mono.vars, List.forall_mem_singleton]
      exact hf start (by omega) (Nat.lt_of_lt_of_le hb he)
    have ht := it Γ (start + 1) hc (fun x hl hu => hf x (by omega) (Nat.lt_of_lt_of_le hu he))
    have hu := iu Γ mid hc (fun x hl hu => hf x (by omega) hu)
    simp only [generate, List.forall_mem_cons, List.forall_mem_append]
    exact ⟨ha, ⟨ht.1, within_arrow hu.1 ha⟩, ht.2, hu.2⟩

theorem generate_scoped (Γ : Fin d → Pattern n) (start : Nat) (e : Expr F d)
    (h : ∀ i x, x ∈ (Γ i).vars → x < start) :
    let g := generate Γ start e
    (∀ x ∈ g.type.vars, x < g.next) ∧
      ∀ c ∈ g.constraints, ∀ x ∈ c.1.vars ++ c.2.vars, x < g.next := by
  have hn := next_ge Γ start e
  obtain ⟨ht, hs⟩ := within_generate (· < (generate Γ start e).next) Γ start e
    (fun i x hx => Nat.lt_of_lt_of_le (h i x hx) hn) (fun _ _ hx => hx)
  refine ⟨ht, fun c hc => ?_⟩
  rw [List.forall_mem_append]
  exact hs c hc

end Silmaril.Logic.Lem.Inference.Proofs
