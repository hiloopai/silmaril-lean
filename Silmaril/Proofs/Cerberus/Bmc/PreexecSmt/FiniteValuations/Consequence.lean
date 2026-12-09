module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Logic.Smt.Institution.Defs
import Silmaril.Logic.Smt.FiniteGuarded.Staged.Thms

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Proofs

open Preexec Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Institution (scriptRoom)
open FiniteGuarded.Staged (Agrees eval_append)

private theorem insert_iff (s : Script) (Γ : Set Script) (q : Script) :
    scriptRoom.Entails (insert s Γ) q ↔
      ∀ ρ : Model, s.Holds ρ → (∀ t ∈ Γ, t.Holds ρ) → q.Holds ρ := by
  constructor
  · exact fun h ρ hs hΓ => h ρ fun t ht => by
      rcases Set.mem_insert_iff.mp ht with rfl | ht
      · exact hs
      · exact hΓ t ht
  · exact fun h ρ hs => h ρ (hs s (Set.mem_insert _ _)) (fun t ht => hs t (Set.mem_insert_of_mem _ ht))

theorem entails_iff {σ : Type} {p : Preexecution σ} (m : Metadata p)
    (domain : List σ) (Γ : Set Script) (q : Script) :
    scriptRoom.Entails (insert (script m domain) Γ) q ↔
      ∀ v ∈ domain, scriptRoom.Entails (insert (m.script v) Γ) q := by
  simp only [insert_iff]
  constructor
  · exact fun h v hv ρ hs => h ρ ((holds_iff m domain ρ).mpr ⟨v, hv, hs⟩)
  · intro h ρ hs
    obtain ⟨v, hv, ht⟩ := (holds_iff m domain ρ).mp hs
    exact h v hv ρ ht

private theorem transport {s : Script} {ρ τ : Model}
    (ha : Agrees s.decls ρ τ) (hs : s.Holds ρ) : s.Holds τ := by
  simp only [Script.Holds, List.all_eq_true, beq_iff_eq] at hs ⊢
  refine ⟨fun d hd => ?_, fun t ht => ?_⟩
  · rw [ha d hd]
    exact hs.1 d hd
  · simpa only [List.append_nil] using eval_append (Δ := []) ha (hs.2 t ht)

theorem selected_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p)
    (Γ : Set Script) (q : Script)
    (hΓ : ∀ s ∈ Γ, s.decls ⊆ WitnessSmt.declarations (ids p).length)
    (hq : q.decls ⊆ WitnessSmt.declarations (ids p).length) :
    scriptRoom.Entails (insert (Selected.script m) Γ) q ↔
      scriptRoom.Entails (insert (script m (Logic.boolDomain k)) Γ) q := by
  rw [insert_iff, insert_iff]
  constructor
  · intro h ρ hu hb
    obtain ⟨v, -, hv⟩ := (holds_iff m _ ρ).mp hu
    obtain ⟨ht, -, ha⟩ := Selected.extend m hv
    have result := h _ ht fun s hs => transport (fun d hd => ha d (hΓ s hs hd)) (hb s hs)
    exact transport (fun d hd => (ha d (hq hd)).symm) result
  · exact fun h ρ ht => h ρ (Selected.restrict m ht)

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence.Proofs
