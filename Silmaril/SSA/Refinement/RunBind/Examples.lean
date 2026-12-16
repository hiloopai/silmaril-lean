module

public import Silmaril.SSA.Refinement.Outbox.N5
public import Silmaril.SSA.Refinement.RunBind.Defs
public import Silmaril.SSA.Refinement.RunBind.Calculus
import Silmaril.Proofs.SSA.Refinement.RunBind.Example

/-! # Sequencing across a fork in Neel Krishnaswami's standard model

A newly forked child's id can cross the sequencing boundary. For
every fresh id there is a return while the child is still live.
See `docs/ssa/ssa-v2/comparisons/run-bind.md`. -/

public section

namespace SSA.Refinement.RunBind.Example

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

variable {A : Type} [DecidableEq A] [Infinite A] {D : Finset A} {a t : A}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem

theorem supported : FunSupports (↑D : Set A) (finish A) :=
  Proofs.supported

omit [Infinite A] in
theorem handles_supported : Supports (↑D : Set A) (handles A) :=
  Proofs.handles_supported

/-- A fixed intermediate post admits all handles. -/
theorem first : ValidRuns M sem (fun _ => handles A) (fun _ => ∅) D (spawn A) emp :=
  Proofs.first

/-- Sequencing with the sharper fresh-handle post gives precisely this bound. -/
theorem valid : ValidRuns M sem (fun _ => returns A (↑D : Set A)ᶜ)
    (fun _ => ∅) D (program A) emp :=
  Proofs.valid

theorem starts (ht : t ∈ D) :
    Start (observer A) D Tbl.nil t emp none .unit ∧ Fits sem (initial A t) emp :=
  Proofs.starts ht

/-- Scheduler steps alone suffice. The handle is detached, the child
is live and the principal has returned its name with no resources. -/
theorem live_exit (ht : t ∈ D) (ha : a ∉ D) :
    ∃ K σ, (sys M sem (observer A)).SReach (D, initial A t, .unit) (K, σ, .unit) ∧
      a ∈ σ.pool.dom ∧ σ.th.val a = none ∧ σ.out.val t = some (a, emp) :=
  Proofs.live_exit ht ha

/-- Exact characterization of every fixed return post, even for empty D. -/
theorem valid_iff {P : Set (A × Owned A)} :
    ValidRuns M sem (fun _ => P) (fun _ => ∅) D (program A) emp ↔
      ∀ a ∉ D, (a, emp) ∈ P :=
  Proofs.valid_iff

/-- The test on initially known pairs includes a handle for each known id. -/
theorem test_inhabited (ht : t ∈ D) :
    ∃ r : Owned A, supp (𝔸 := A) t ⊆ D ∧ supp r ⊆ D ∧ (t, r) ∈ handles A :=
  Proofs.test_inhabited ht

/-- Refutes restricting the continuation check to pairs supported by D,
even with `first`, `supported` and `handles_supported`. -/
theorem initial_test_fails :
    (∀ x r, supp (𝔸 := A) x ⊆ D → supp r ⊆ D → (x, r) ∈ handles A →
      ValidRuns M sem (fun _ => returns A D) (fun _ => ∅) D (finish A x) r) ∧
    ¬ ValidRuns M sem (fun _ => returns A D) (fun _ => ∅) D (program A) emp :=
  Proofs.initial_test_fails

/-- Prefix any run-valid program at a known zero cell by Krishnaswami's N5
fork, join and read. The exact intermediate cell is a return frame which
the wide join annotation alone cannot guarantee (`Outbox.N5.separation`). -/
theorem after_wide {Y : Type} [Nominal A Y] {Post : Finset A → Set (Y × Owned A)}
    {c : Tree (thrSigF A (Std.Fml A) (Std.modelD16 A).sig).R Y}
    {l : A} (hl : l ∈ D)
    (next : ValidRuns M sem Post (fun _ => ∅) D c (Outbox.N5.part l (.num 0))) :
    ValidRuns M sem Post (fun _ => ∅) D
      (Tree.bind (Outbox.N5.wide l) (fun _ => c)) (Outbox.N5.part l (.num 0)) :=
  Proofs.after_wide hl next

end SSA.Refinement.RunBind.Example
