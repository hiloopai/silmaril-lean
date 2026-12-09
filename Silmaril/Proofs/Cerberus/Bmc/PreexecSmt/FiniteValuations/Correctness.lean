module

import Silmaril.Cerberus.Bmc.CatSmt.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Defs
public import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Proofs

open Preexec Silmaril.Logic.Smt

private theorem disj_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ)
    {ρ : Model} {w : WitnessSmt.Choices (ids p).length} (h : WitnessSmt.Represents ρ w) :
    let Γ := WitnessSmt.declarations (ids p).length
    (CatSmt.anyTerms (domain.map fun v => CatSmt.allTerms (WitnessSmt.bodyTerms (m.fixed v)))).eval Γ ρ =
      some (.bool true) ↔
      ∃ v ∈ domain, ∀ t ∈ WitnessSmt.bodyTerms (m.fixed v), t.eval Γ ρ = some (.bool true) :=
  CatSmt.eval_any_all_iff domain (fun v => WitnessSmt.bodyTerms (m.fixed v))
    (fun v _ => WitnessSmt.body_eval_bool h (m.fixed v))

theorem holds_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) (ρ : Model) :
    (script m domain).Holds ρ ↔ ∃ v ∈ domain, (m.script v).Holds ρ := by
  have splitAssertions (v : σ) : WitnessSmt.assertions (m.fixed v) =
      WitnessSmt.ranges (ids p).length ++ WitnessSmt.bodyTerms (m.fixed v) :=
    List.append_assoc _ _ _
  simp only [script, Metadata.script, WitnessSmt.script, splitAssertions,
    WitnessSmt.script_holds_terms, List.forall_mem_append, List.forall_mem_singleton]
  constructor
  · rintro ⟨hs, hr, hd⟩
    have hw := WitnessSmt.decode_represents hs ((WitnessSmt.eval_ranges_iff hs).mp hr)
    obtain ⟨v, hv, hb⟩ := (disj_iff m domain hw).mp hd
    exact ⟨v, hv, hs, hr, hb⟩
  · rintro ⟨v, hv, hs, hr, hb⟩
    have hw := WitnessSmt.decode_represents hs ((WitnessSmt.eval_ranges_iff hs).mp hr)
    exact ⟨hs, hr, (disj_iff m domain hw).mpr ⟨v, hv, hb⟩⟩

theorem sat_iff {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ) :
    (script m domain).Sat ↔ ∃ v ∈ domain, ∃ w : WitnessSmt.Choices (ids p).length,
      WitnessSmt.Passes (m.fixed v) w := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨v, hv, hm⟩ := (holds_iff m domain ρ).mp hm
    exact ⟨v, hv, (WitnessSmt.script_sat_iff (m.fixed v)).mp ⟨ρ, hm⟩⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨ρ, hm⟩ := (WitnessSmt.script_sat_iff (m.fixed v)).mpr hw
    exact ⟨ρ, (holds_iff m domain ρ).mpr ⟨v, hv, hm⟩⟩

theorem sat_iff_checked {σ : Type} {p : Preexecution σ} (m : Metadata p) (domain : List σ)
    (hp : m.checkPartition = true) (display : Bool) : (script m domain).Sat ↔ ∃ v ∈ domain,
      ∃ w r, ConcreteRC11.run p v (m.candidate w) display = .ok (.checked r) ∧ r.consistent = true := by
  constructor
  · rintro ⟨ρ, hm⟩
    obtain ⟨v, hv, hm⟩ := (holds_iff m domain ρ).mp hm
    exact ⟨v, hv, (PreexecSmt.script_sat_iff m v hp display).mp ⟨ρ, hm⟩⟩
  · rintro ⟨v, hv, hw⟩
    obtain ⟨ρ, hm⟩ := (PreexecSmt.script_sat_iff m v hp display).mpr hw
    exact ⟨ρ, (holds_iff m domain ρ).mpr ⟨v, hv, hm⟩⟩

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Proofs
