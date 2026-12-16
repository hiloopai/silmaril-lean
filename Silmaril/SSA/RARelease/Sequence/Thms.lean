module

public import Silmaril.SSA.RARelease.Sequence.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Reflection
import Silmaril.Proofs.SSA.RARelease.Sequence.Soundness

/-!
# Comparing exact outcomes across arbitrary alternation

See [the guide](../../../../docs/projects/compilers/ssa-v2/comparisons/ra-sequence.md).
-/

@[expose] public section

namespace SSA.RARelease.Sequence

open RADKL Nom

variable {n : ℕ} {V X : Type} {μ ρ : Mem n V} {m : Msg n V} {a w : View n}
  {p q : Prog n V X} {x : X} {c : Tick n}

/-- This extension uses exactly the earlier pinned compiler on its domain. -/
theorem ofProgram_tree (p : Program n V X) : (ofProgram p).tree = compile p :=
  Proofs.ofProgram_tree p

/-- The primitive store requires exactly the segment, vacancy and view
conditions in DKL Fig. 5. Validity of the new memory follows. -/
theorem publishes_iff (hm : ValidMem μ) (ha : Down μ a) :
    Publishes μ a m ↔ m.start < m.time ∧ a m.loc < m.time ∧
      m.view = Function.update a m.loc m.time ∧
      ∀ d ∈ μ, d.loc = m.loc → d.time ≤ m.start ∨ m.time ≤ d.start :=
  Proofs.publishes_iff hm ha

theorem Run.grows (r : Run p μ a ρ w x) : μ ⊆ ρ := Proofs.growth r

/-- No approximation of either delimiter view or either memory. -/
theorem Run.sound (r : Run p μ a ρ w x) (hm : ValidMem μ) (ha : Down μ a) :
    (Trace.mk a [(μ, ρ)] w).Valid ∧ p.concrete ⟨a, [(μ, ρ)], w⟩ x :=
  Proofs.sound_run r hm ha

variable [Nominal ℕ V] [Nominal ℕ X] {h : RA.WStore ℕ V}

theorem safe (p : Prog n V X) (rep : Represents c μ a h) :
    ¬ (raW ℕ V).Faults p.tree h ∧ ¬ (raW ℕ V).Diverges p.tree h :=
  Proofs.safety p (RARelease.Proofs.owns rep)

theorem exits_unbound {B l} (ex : (raW ℕ V).Exits p.tree h B x l) : B = ∅ :=
  (Proofs.unpack ex).1

variable [Finite V]

/-- Rank the whole target, including future writes, before running either
program. The representation holds with the same clock at both ends. -/
theorem run_iff_exit (rep : Represents c μ a h) (ord : Ranks c ρ) (sub : μ ⊆ ρ) :
    Run p μ a ρ w x ↔ ∃ l, (raW ℕ V).Exits p.tree h ∅ x l ∧ Represents c ρ w l :=
  Proofs.run_iff_exit rep ord sub

/-- Krishnaswami's original order, with all parts in the precondition and
all compatible frames, compares exactly the uninterrupted rational outcomes. -/
theorem refines_iff : (raW ℕ V).Refines p.tree q.tree (compatible n V) ↔ Matches p q :=
  ⟨Proofs.transfer, Proofs.reflect⟩

/-- Both DKL denotations of the specification contain each exact
evaluation of the implementation, as a single transition. -/
theorem refines_trace (ref : (raW ℕ V).Refines p.tree q.tree (compatible n V))
    (hm : ValidMem μ) (ha : Down μ a) (r : Run p μ a ρ w x) :
    q.concrete ⟨a, [(μ, ρ)], w⟩ x ∧ q.abstractDen ⟨a, [(μ, ρ)], w⟩ x := by
  obtain ⟨ok, tr⟩ := (refines_iff.mp ref μ a ρ w x hm ha r).sound hm ha
  exact ⟨tr, .seed ok tr⟩

end SSA.RARelease.Sequence
