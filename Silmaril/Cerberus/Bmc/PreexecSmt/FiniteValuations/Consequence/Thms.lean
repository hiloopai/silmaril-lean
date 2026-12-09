module

public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Selected.Thms
public import Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Thms
public import Silmaril.Logic.Smt.Institution.Defs
import Silmaril.Proofs.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence

/-! Consequence in the existing SMT script room. All sentences are interpreted
in one assignment. No partition check or source realization is needed. -/

public section
namespace Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence

open Preexec Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Institution (scriptRoom)

/-- A consequence of the finite union in any background theory is precisely
a consequence of each listed valuation in that same theory. -/
theorem entails_iff {σ : Type} {p : Preexecution σ} (m : Metadata p)
    (domain : List σ) (Γ : Set Script) (q : Script) :
    scriptRoom.Entails (insert (script m domain) Γ) q ↔
      ∀ v ∈ domain, scriptRoom.Entails (insert (m.script v) Γ) q :=
  Proofs.entails_iff m domain Γ q

/-- Tagging preserves and reflects consequences over the original selector and
clock declarations. Both the background and conclusion have this restriction. -/
theorem selected_iff {k : Nat} {p : Preexecution (Fin k → Bool)} (m : Metadata p)
    (Γ : Set Script) (q : Script)
    (hΓ : ∀ s ∈ Γ, s.decls ⊆ WitnessSmt.declarations (ids p).length)
    (hq : q.decls ⊆ WitnessSmt.declarations (ids p).length) :
    scriptRoom.Entails (insert (Selected.script m) Γ) q ↔
      scriptRoom.Entails (insert (script m (Logic.boolDomain k)) Γ) q :=
  Proofs.selected_iff m Γ q hΓ hq

end Silmaril.Cerberus.Bmc.PreexecSmt.FiniteValuations.Consequence
