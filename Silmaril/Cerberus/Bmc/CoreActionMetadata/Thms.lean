module

public import Silmaril.Cerberus.Bmc.CoreActionMetadata.Defs
import Silmaril.Proofs.Cerberus.Bmc.CoreActionMetadata.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreActionMetadata

open Core CoreAdapter Preexec PreexecCat

variable {M : MemoryModel} {a bty sym σ : Type}

/-- The classifier accepts exactly the declarative singleton syntax cases. -/
theorem classify_iff (id : ActionId) (act : PolarizedAction M a bty sym) (entry : Entry) :
    classify id act = some entry ↔ Classifies id act entry :=
  Proofs.Cerberus.Bmc.CoreActionMetadata.classify_iff id act entry

/-- Collection preserves the exact order and classification of the supplied occurrences. -/
theorem collect_exact (idsOf : Ids) (xs : List (Path × PolarizedAction M a bty sym))
    (rows : List (Path × Entry)) (h : collect idsOf xs = some rows) : List.Forall₂ (RowMatches idsOf) xs rows :=
  Proofs.Cerberus.Bmc.CoreActionMetadata.collect_exact idsOf xs rows h

/-- Exact positional correspondence, including occurrences in inactive arms. -/
theorem generate_exact (ρ : CoreGuard.Bindings Sym σ) (idsOf : Ids) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (out : Generated σ) (h : generate ρ idsOf e deps = some out) :
    ScopedBody.lowerPreexec ρ (fun p _ => Entries.leafAt out.rows p) e deps = .ok out.preexec ∧
    List.Forall₂ (RowMatches idsOf) (occurrences [] e) out.rows :=
  Proofs.Cerberus.Bmc.CoreActionMetadata.generate_exact ρ idsOf e deps out h

/-- Every generated row has a Core occurrence, its supplied ID, and a derived
classification. The generator uses the same rows as its leaf facts. -/
theorem generate_sound (ρ : CoreGuard.Bindings Sym σ) (idsOf : Ids) (e : Expr M a BaseType Sym)
    (deps : DependencyCandidates) (out : Generated σ) (h : generate ρ idsOf e deps = some out) :
    ScopedBody.lowerPreexec ρ (fun p _ => Entries.leafAt out.rows p) e deps = .ok out.preexec ∧
    ∀ p info, (p, info) ∈ out.rows →
      ∃ act, (p, act) ∈ occurrences [] e ∧ idsOf p = some info.id ∧ Classifies info.id act info :=
  Proofs.Cerberus.Bmc.CoreActionMetadata.generate_sound ρ idsOf e deps out h

/-- Metadata indexing preserves the action ID and syntax polarity at that vertex. -/
theorem Generated.entry_signature (g : Generated σ) (v : Vertex g.preexec) :
    some (g.entry v).signature = ((allActions g.preexec).map (fun x => (x.id, x.polarity)))[v.val]? :=
  Proofs.Cerberus.Bmc.CoreActionMetadata.entry_signature g v

end Silmaril.Cerberus.Bmc.CoreActionMetadata
