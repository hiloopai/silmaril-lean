module

public import Silmaril.SSA.RARelease.Sequence.Readback.Defs
import Silmaril.Proofs.SSA.RARelease.Sequence.Interruption
import Silmaril.Proofs.SSA.RARelease.Sequence.Law

/-! Write-read elimination, the exact reverse test and two separate
obstructions to replacing the universal history and clock quantifiers. -/

@[expose] public section

namespace SSA.RARelease.Sequence

open RADKL Nom Traces Silmaril.SSA.RAMovingFrame

variable {n : ℕ} {V X : Type} {μ : Mem n V} {a : View n} {c : Tick n}

/-- DKL's write-read elimination compares all interrupted concrete traces. -/
theorem write_read (i : Fin n) (v : V) : Incl (forward i v).concrete (readback i v).concrete :=
  Proofs.write_read i v

theorem write_read_abstract (i : Fin n) (v : V) :
    Incl (forward i v).abstractDen (readback i v).abstractDen := (write_read i v).close

section Pinned

variable [Nominal ℕ V] {h : RA.WStore ℕ V}

theorem compact_appends (rep : Represents (rank μ) μ a h) (i : Fin n) :
    Appends h.val n i.val := Proofs.compact_appends rep i

variable [Finite V] [Nominal ℕ X]

/-- The pinned order permits substitution in any sequential continuation. -/
theorem eliminate (i : Fin n) (v : V) (f : V → Prog n V X) :
    (raW ℕ V).Refines (Prog.put i v (f v)).tree (Prog.put i v (.get i f)).tree (compatible n V) :=
  Proofs.eliminate i v f

/-- Even with equal payloads a late acquire changes the exact reader. -/
theorem reverse_iff (rep : Represents c μ a h) (i : Fin n) (v : V) :
    (raW ℕ V).RefAt (readback i v).tree (forward i v).tree h ↔ Appends h.val n i.val :=
  ⟨Proofs.necessary rep, Proofs.introduce i v Prog.ret (RARelease.Proofs.owns rep)⟩

/-- Every compactly ranked part passes the reverse test under every frame. -/
theorem compact (rep : Represents (rank μ) μ a h) (i : Fin n) (v : V) :
    (raW ℕ V).Refines (readback i v).tree (forward i v).tree {h} := by
  rintro _ rfl _ _ j
  exact (reverse_iff (rep.frame j) i v).mpr (compact_appends (rep.frame j) i)

end Pinned

namespace Boundary
open RADKL.Boundary (pair old recent initial)

/-- After inserting false at 1 the reader may see the old true at 2. -/
theorem gap_run : Run (readback 0 false) (pair 1) old.view filled (recent 1).view true :=
  Proofs.gap_run

/-- Extending the right segment to cover the gap forbids this result. -/
theorem no_gap {ρ w} : ¬ Run (readback 0 false) (pair 0) old.view ρ w true := Proofs.no_gap

/-- Every packing of the gapped state also represents its gapless twin. -/
theorem same_packing {c h} (rep : Represents c (pair 1) old.view h) :
    Represents c (pair 0) old.view h := Proofs.same_packing rep

/-- Visible even after all abstract rewrites. -/
theorem excludes (t : Trace 1 Bool) : ¬ (forward 0 false).abstractDen t true := Proofs.excludes t

/-- None of the three global inclusions holds in the reverse direction. -/
theorem negative :
    ¬ (raW ℕ Bool).Refines (readback (n := 1) 0 false).tree (forward (n := 1) 0 false).tree
      (compatible 1 Bool) ∧
    ¬ Incl (readback (n := 1) 0 false).concrete (forward 0 false).concrete ∧
    ¬ Incl (readback (n := 1) 0 false).abstractDen (forward 0 false).abstractDen :=
  Proofs.negative

/-- Unlike a read prefix followed by releases, one packing per state
fails even if it is tested with every frame. -/
theorem one_packing_fails :
    let p := readback (n := 1) 0 false
    let q := forward (n := 1) 0 false
    (∀ μ a, ValidMem μ → Down μ a → ∃ c h, Represents (n := 1) c μ a h ∧
      (raW ℕ Bool).Refines p.tree q.tree {h}) ∧
    ¬ (raW ℕ Bool).Refines p.tree q.tree (compatible 1 Bool) ∧
    ¬ Incl p.abstractDen q.abstractDen := by
  refine ⟨fun μ a hm ha => ?_, negative.1, negative.2.2⟩
  obtain ⟨h, rep⟩ := represents_exists hm ha (ranks_rank μ)
  exact ⟨_, h, rep, compact rep 0 false⟩

/-- All clocks and all frames of the single-message opening history. -/
theorem initial_exact {c h} (rep : Represents c initial old.view h) :
    (raW ℕ Bool).Refines (readback (n := 1) 0 false).tree (forward (n := 1) 0 false).tree {h} :=
  Proofs.initial_exact rep

/-- At that same opening, DKL permits interference on the owned history. -/
theorem interruption : (readback 0 false).concrete interrupted true ∧
    (readback 0 false).abstractDen interrupted true ∧ ¬ (forward 0 false).abstractDen interrupted true :=
  ⟨Proofs.interrupted_trace.2, .seed Proofs.interrupted_trace.1 Proofs.interrupted_trace.2, excludes _⟩

end Boundary
end SSA.RARelease.Sequence
