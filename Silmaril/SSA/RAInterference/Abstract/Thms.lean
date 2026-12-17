module

public import Silmaril.SSA.RAInterference.Exact.Thms
import Silmaril.Proofs.SSA.RAInterference.Inclusion

/-!
# All-history refinement implies interrupted abstract inclusion

New Silmaril proof for Neel Krishnaswami, *ssa-v2*, §9.5(g).
The model is the retroactive abstract denotation of Dvir, Kammar and Lahav.
See [the comparison guide](../../../../docs/ssa/ssa-v2/comparisons/ra-interference.md).
-/

@[expose] public section

namespace SSA.RAInterference

open RADKL RARelease.Sequence RARelease.Traces Nom

variable {n : ℕ} {V X : Type} {t : Trace n V} {x : X} {p q : Prog n V X}

/-- On valid chronicles, exact interrupted executions generate the
entire abstract denotation. Tighten alone suffices to recover concrete
traces that use larger views at intermediate releases. -/
theorem abstract_generators : p.abstractDen t x ↔
    RARelease.Traces.Close AbstractStep (fun u y => Executes u.last y p u.first u.steps) t x :=
  Proofs.generators

/-- A necessary and sufficient interrupted test, quantifying over
operational paths of the implementation only. -/
theorem abstract_incl_iff : Incl p.abstractDen q.abstractDen ↔
    ∀ t x, t.Valid → Executes t.last x p t.first t.steps → q.abstractDen t x :=
  Proofs.abstract_iff

/-- No restriction on the number or alternation of reads and writes,
or on the keys changed by the environment. -/
theorem matches_abstract (ref : Matches p q) : Incl p.abstractDen q.abstractDen :=
  abstract_incl_iff.mpr fun _ _ ok r => .seed ok (matches_interrupted ref ok r)

/-- With at most one key, a release overwrites every coordinate.
Intermediate forwarding then adds no new concrete traces. -/
theorem single_iff [Subsingleton (Fin n)] :
    p.concrete t x ↔ t.Valid ∧ Executes t.last x p t.first t.steps :=
  ⟨fun h => let ⟨v, l⟩ := placed_of_concrete h; ⟨v, Proofs.single l v⟩,
    fun h => concrete_iff.mpr ⟨h.1, Proofs.executes_placed h.2⟩⟩

theorem single_concrete [Subsingleton (Fin n)] (ref : Matches p q) :
    Incl p.concrete q.concrete := by
  intro t x h
  obtain ⟨ok, r⟩ := single_iff.mp h
  exact matches_interrupted ref ok r

/-- Krishnaswami's original order at every represented opening part
and every compatible frame implies inclusion of the closed DKL
abstract denotations, including arbitrary finite interruptions. -/
theorem refines_abstract [Nominal ℕ V] [Nominal ℕ X] [Finite V]
    (ref : (raW ℕ V).Refines p.tree q.tree (compatible n V)) : Incl p.abstractDen q.abstractDen :=
  matches_abstract (refines_iff.mp ref)

end SSA.RAInterference
