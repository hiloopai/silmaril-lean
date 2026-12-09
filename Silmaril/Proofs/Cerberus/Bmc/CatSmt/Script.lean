module

public import Silmaril.Proofs.Cerberus.Bmc.CatSmt.Program

public section
namespace Silmaril.Cerberus.Bmc.CatSmt.Proofs

open Cat Silmaril.Logic.Smt

private theorem script_decls (Γ : List (String × Ty)) (ts : List Term) : (script Γ ts).decls = Γ := by
  simp [script, Script.decls, List.filterMap_map, Function.comp_def]

private theorem script_asserts (Γ : List (String × Ty)) (ts : List Term) : (script Γ ts).asserts = ts := by
  simp [script, Script.asserts, List.filterMap_map, Function.comp_def]

theorem script_holds_terms (Γ : List (String × Ty)) (ts : List Term) (ρ : Model) :
    (script Γ ts).Holds ρ ↔ (∀ d ∈ Γ, (ρ d.1).hasSort d.2 = true) ∧
      ∀ t ∈ ts, t.eval Γ ρ = some (.bool true) := by
  rw [Script.Holds, script_decls, script_asserts]
  simp only [List.all_eq_true, beq_iff_eq]

theorem holds_iff {n : Nat} {p : Program} {Γ ρ ι η} (h : @Interprets n Γ ρ ι η)
    {ts : List Term} (hc : compileChecks p ι = .ok ts) :
    (script Γ ts).Holds ρ ↔
      (Γ.all fun d => (ρ d.1).hasSort d.2) = true ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true := by
  have he := evalChecks h p
  rw [hc] at he
  cases hb : p.evalChecks η with
  | error e => simp [hb, Except.map] at he
  | ok bs =>
    have hvals : ts.map (Term.eval Γ ρ) = bs.map (some ∘ Val.bool) := by
      simpa [hb, Except.map] using he
    rw [Script.Holds, script_decls, script_asserts]
    have hall : (ts.all fun t => t.eval Γ ρ == some (.bool true)) = bs.all id := by
      let f : Option Val → Bool := fun v => v == some (.bool true)
      change ts.all (f ∘ Term.eval Γ ρ) = bs.all id
      rw [← List.all_map, hvals, List.all_map]
      congr 1
      funext b
      cases b <;> rfl
    simp [hall]

theorem sat_iff {n : Nat} {p : Program} {Γ ι} {ts : List Term} (hc : compileChecks p (ι : Inputs n) = .ok ts)
    (total : ∀ ρ : Model, (Γ.all fun d => (ρ d.1).hasSort d.2) = true → ∃ η, Interprets Γ ρ ι η) :
    (script Γ ts).Sat ↔ ∃ (η : Env n) (ρ : Model), Interprets Γ ρ ι η ∧
      (Γ.all fun d => (ρ d.1).hasSort d.2) = true ∧
      ∃ bs, p.evalChecks η = .ok bs ∧ bs.all id = true := by
  constructor
  · rintro ⟨ρ, hm⟩
    have hs := hm.1
    rw [script_decls] at hs
    obtain ⟨η, hi⟩ := total ρ hs
    exact ⟨η, ρ, hi, (holds_iff hi hc).mp hm⟩
  · rintro ⟨η, ρ, hi, hm⟩
    exact ⟨ρ, (holds_iff hi hc).mpr hm⟩

end Silmaril.Cerberus.Bmc.CatSmt.Proofs
