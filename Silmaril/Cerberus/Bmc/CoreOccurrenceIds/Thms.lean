module

public import Silmaril.Cerberus.Bmc.CoreOccurrenceIds.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreOccurrenceIds.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreOccurrenceIds

open Core CoreAdapter Preexec PreexecCat

/-- No distinct paths encode the same ID, including paths of different depths. -/
theorem idOf_injective (p q : Path) (id : ActionId) (hp : idOf p = some id) (hq : idOf q = some id) :
    p = q := Proofs.Cerberus.Bmc.CoreOccurrenceIds.idOf_injective p q id hp hq

theorem idOf_exists (p : Path) : (∃ id, idOf p = some id) ↔ ∀ i ∈ p, i < 2 :=
  Proofs.Cerberus.Bmc.CoreOccurrenceIds.idOf_exists p

/-- Every enumerated action occurrence has a local ID. -/
theorem occurrence_has_id {M : MemoryModel} {a bty sym : Type} (e : Expr M a bty sym)
    (o : Path × PolarizedAction M a bty sym) (h : o ∈ CoreActionMetadata.occurrences [] e) :
    ∃ id, idOf o.1 = some id :=
  Proofs.Cerberus.Bmc.CoreOccurrenceIds.occurrence_has_id e o h

theorem occurrence_paths_nodup {M : MemoryModel} {a bty sym : Type} (p : Path) (e : Expr M a bty sym) :
    ((CoreActionMetadata.occurrences p e).map Prod.fst).Nodup :=
  Proofs.Cerberus.Bmc.CoreOccurrenceIds.occurrence_paths_nodup p e

/-- Successful generation has unique IDs and exactly one static row per
source occurrence, in the enumerator's order, with no extra rows. -/
theorem generate_exact {M : MemoryModel} {a σ : Type} (ρ : CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (out : CoreActionMetadata.Generated σ)
    (h : generate ρ e deps = some out) :
    idsUnique out.preexec ∧
      List.Forall₂ (CoreActionMetadata.RowMatches idOf) (CoreActionMetadata.occurrences [] e) out.rows :=
  Proofs.Cerberus.Bmc.CoreOccurrenceIds.generate_exact ρ e deps out h

/-- The metadata at a generated vertex comes from the corresponding numbered
Core occurrence and has exactly its static classification. -/
theorem vertex_source {M : MemoryModel} {a σ : Type} (ρ : CoreGuard.Bindings Sym σ)
    (e : Expr M a BaseType Sym) (deps : DependencyCandidates) (out : CoreActionMetadata.Generated σ)
    (h : generate ρ e deps = some out) (v : Vertex out.preexec) :
    ∃ occ, (CoreActionMetadata.occurrences [] e)[v.val]? = some occ ∧
      idOf occ.1 = some (out.entry v).id ∧ CoreActionMetadata.Classifies (out.entry v).id occ.2 (out.entry v) :=
  Proofs.Cerberus.Bmc.CoreOccurrenceIds.vertex_source ρ e deps out h v

end Silmaril.Cerberus.Bmc.CoreOccurrenceIds
