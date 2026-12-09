module

public import Silmaril.Cerberus.Bmc.ScalarParamInit.Defs
import Silmaril.Proofs.Cerberus.Bmc.ScalarParamInit.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ScalarParamInit

open Core Preexec

variable {M : MemoryModel} {a σ : Type}

/-- Exactly one emitted row for the admitted object-pointer/int annotation;
the row retains the declaration and its indexed observations. -/
theorem project_iff (p : Parameter) (in_ : ScalarInputs p) (r : Row) :
    project p in_ = some r ↔ p.type = .object .pointer ∧
      (∃ ann, p.objectType = .mk ann (.basic (.integer (.signed .int)))) ∧ r = ⟨p, in_⟩ :=
  Proofs.Cerberus.Bmc.ScalarParamInit.project_iff p in_ r

/-- The static table has the same positional IDs and polarities as the full
Preexec carrier: the new row is first and the body rows keep their order. -/
theorem entries_aligned (g : Generated σ) :
    g.entries.map CoreActionMetadata.Entry.signature =
      (allActions g.preexec).map (fun x => (x.id, x.polarity)) :=
  Proofs.Cerberus.Bmc.ScalarParamInit.entries_aligned g

/-- Fresh ordinary IDs and the reserved initial thread mean the raw prefix
product contributes neither `po` nor `asw` (nor any filtered dependency).
Only the initial action partition changes. -/
theorem source_build (r : Row) (s : SourceInput σ)
    (ha : ∀ x ∈ s.actions, x.id ≠ initId ∧ s.threadOf x.id ≠ s.initialThread)
    (ho : ∀ e ∈ s.order, e.1 ≠ initId ∧ e.2 ≠ initId)
    (hp : s.parent s.initialThread = none)
    (hn : ∀ t, t ≠ s.initialThread → s.parent t ≠ some s.initialThread) :
    (r.source s).build = r.attach s.build :=
  Proofs.Cerberus.Bmc.ScalarParamInit.source_build r s ha ho hp hn

/-- Successful generation is the scalar projection plus the checked Core
body, with a disjoint initial ID and exactly the pinned no-global prefix
construction followed by the existing partition/order filters. -/
theorem generate_exact (p : Parameter) (in_ : ScalarInputs p) (ρ : CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (g : Generated σ)
    (h : generate p in_ ρ e deps = some g) :
    project p in_ = some g.row ∧
      List.Forall₂ (CoreActionMetadata.RowMatches CoreOccurrenceIds.idOf)
        (CoreActionMetadata.occurrences [] e) g.body.rows ∧
      g.preexec.initialActions = [g.row.action] ∧ idsUnique g.preexec ∧
      ∃ (t : ScopedBody.Scope σ) (b : CorePreexec.Body σ),
        ScopedBody.Scoped ρ e t ∧
        CoreAdapter.Lowers (t.facts (fun path _ => CoreActionMetadata.Entries.leafAt g.body.rows path)) [] e b ∧
        g.body.preexec = (b.sourceInput deps).build ∧ g.preexec = (g.row.source (b.sourceInput deps)).build :=
  Proofs.Cerberus.Bmc.ScalarParamInit.generate_exact p in_ ρ e deps g h

end Silmaril.Cerberus.Bmc.ScalarParamInit
