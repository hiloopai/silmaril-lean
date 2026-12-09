module

public import Silmaril.Cerberus.Bmc.WitnessSmt.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.Script

@[expose] public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.Proofs

open Silmaril.Logic.Smt Cat

-- `Term.eval` uses declarations for name membership only. A successful
-- evaluation witnesses membership for all variable occurrences, not a sort
-- check for arbitrary models. The resulting equality holds even at models
-- where an operator subsequently fails to evaluate.
mutual
private theorem term_append {Γ Δ : List (String × Ty)} {ρ₀ : Model} {v : Val} (t : Term)
    (h : t.eval Γ ρ₀ = some v) (ρ : Model) : t.eval (Γ ++ Δ) ρ = t.eval Γ ρ := by
  cases t with
  | var x =>
    have hx : (Γ.any fun d => d.1 == x) = true := by
      by_cases hp : (Γ.any fun d => d.1 == x) = true
      · exact hp
      · simp [Term.eval, hp] at h
    simp [Term.eval, List.any_append, hx]
  | bool _ | int _ | bv _ _ => rfl
  | app op args =>
    cases ha : args.eval Γ ρ₀ with
    | none => simp [Term.eval, ha] at h
    | some _ => exact congrArg (·.bind op.apply) (args_append args ha ρ)

private theorem args_append {Γ Δ : List (String × Ty)} {ρ₀ : Model} {vs : List Val} (args : Args)
    (h : args.eval Γ ρ₀ = some vs) (ρ : Model) : args.eval (Γ ++ Δ) ρ = args.eval Γ ρ := by
  cases args with
  | nil => rfl
  | cons t rest =>
    cases ht : t.eval Γ ρ₀ with
    | none => simp [Args.eval, ht] at h
    | some _ =>
      cases hr : rest.eval Γ ρ₀ with
      | none => simp [Args.eval, ht, hr] at h
      | some _ => rw [Args.eval, Args.eval, term_append t ht ρ, args_append rest hr ρ]
end

theorem eval_assertion_bool {n : Nat} (x : Fixed n) {w : Choices n} {ρ : Model}
    (ht : WellTyped n ρ) (hw : Represents ρ w) {t : Term} (h : t ∈ assertions x) :
    ∃ b, t.eval (declarations n) ρ = some (.bool b) := by
  simp only [assertions, List.mem_append] at h
  rcases h with (hr | hb) | hc
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨_, evalRange ht i⟩
  · simp only [baseTerms, List.mem_append] at hb
    rcases hb with (hr | hp) | hh
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      exact ⟨_, evalRead hw x i⟩
    · obtain ⟨a, _, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hp
      exact ⟨_, evalPair hw x a b⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hh
      exact ⟨_, evalClockCheck hw x i⟩
  · have he := CatSmt.eval_compileChecks (interprets hw x) RC11.program
    rw [compiled x] at he
    cases hy : RC11.program.evalChecks (x.env w) with
    | error _ => simp [Except.map, hy] at he
    | ok bs =>
      simp only [Except.map, hy, Except.ok.injEq] at he
      have hm : t.eval (declarations n) ρ ∈ (catTerms x).map (Term.eval (declarations n) ρ) :=
        List.mem_map.mpr ⟨t, hc, rfl⟩
      rw [he] at hm
      obtain ⟨b, _, hb⟩ := List.mem_map.mp hm
      exact ⟨b, hb.symm⟩

theorem eval_assertion_append {n : Nat} (x : Fixed n) {t : Term} (h : t ∈ assertions x)
    (Δ : List (String × Ty)) (ρ : Model) : t.eval (declarations n ++ Δ) ρ = t.eval (declarations n) ρ := by
  let w : Choices n := ⟨id, fun _ => 0⟩
  obtain ⟨_, he⟩ := eval_assertion_bool x (encode_typed w) (encode_represents w) h
  exact term_append t he ρ

theorem eval_rawRfCo {n : Nat} (x : Fixed n) {w : Choices n} {ρ : Model} (h : Represents ρ w)
    (Δ : List (String × Ty)) (a b : Fin n) :
    (rawRf x a b).eval (declarations n ++ Δ) ρ = some (.bool ((x.witness w).rf a b)) ∧
    (rawCo x a b).eval (declarations n ++ Δ) ρ = some (.bool ((x.witness w).co a b)) := by
  have hr := (interprets h x).rel .rf a b
  have hc := (interprets h x).rel .co a b
  exact ⟨(term_append _ hr ρ).trans hr, (term_append _ hc ρ).trans hc⟩

theorem interprets_append {n : Nat} {w : Choices n} {ρ : Model} (h : Represents ρ w)
    (x : Fixed n) (Δ : List (String × Ty)) :
    CatSmt.Interprets (declarations n ++ Δ) ρ (catInputs x) (x.env w) := by
  have hi := interprets h x
  exact ⟨fun i => (term_append _ (hi.active i) ρ).trans (hi.active i),
    fun q i => (term_append _ (hi.set q i) ρ).trans (hi.set q i),
    fun r a b => (term_append _ (hi.rel r a b) ρ).trans (hi.rel r a b)⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.Proofs
