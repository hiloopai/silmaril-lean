module

public import Silmaril.SSA.RAPrograms.Defs
import Silmaril.Proofs.SSA.RAPrograms.Observation

/-!
# Program agreement for the non-atomic fragment of Neel Krishnaswami's RA-F

Start with `region_agrees` for typed programs and `outR_observations` for the
scheduler's actual outcomes. The archive hides the marker and first write
inside one allocation. See `docs/projects/compilers/ssa-v2/comparisons/ra-programs.md`.
-/

public section

namespace SSA.RAF.Program

open Nom RAV
variable {l : Language} {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D B : Finset A} {J K : Archive A} {m n : Mem A} {σ τ : Control l A X}
  {c f : Control l A X × RAV.Views A} {U V U' V' : RAV.Views A} {P : X → Heap A → Prop}

/-- All action trees of either signature use the same scheduler on both sides. -/
theorem program_agrees (t : Code l A X) : Agree t t :=
  Proofs.program_agrees t

/-- Every closed standard SSA region agrees, even without a CSL derivation or a safety premise. -/
theorem region_agrees {T : Std.sigD16.Ty} (r : Ref.CTmD16 (Std.thrD16 A) [] (.arr T) .reg) :
    Agree (region r) (region r) :=
  program_agrees (region r)

/-! ## Observations from related configurations -/

/-- A finite successful prefix ending at a possible fault exists on one side iff on the other. -/
theorem faults_iff (h : Related D J m) (p : Paired J U V) :
    RPoolFaults (l.machine A) (σ, V) m ↔ Faults D (σ, U) J :=
  Proofs.faults_iff h p

/-- Safety ranges over every finite prefix, including the initial configuration. -/
theorem safe_iff (h : Related D J m) (p : Paired J U V) :
    ¬RPoolFaults (l.machine A) (σ, V) m ↔ ∀ f K, Reaches D (σ, U) J f K → ¬Fault f K :=
  Proofs.safe_iff h p

/-- An archive exit compresses with its exact result and erased heap. -/
theorem return_of_archive (h : Related D J m) (p : Paired J U V)
    (ret : MayReturn D (σ, U) J P) : CompactReturn (σ, V) m P :=
  Proofs.return_of_archive h p ret

/-- Unrestricted compact exits may require freshening. Observe them modulo uniform renaming. -/
theorem returns_iff (h : Related D J m) (p : Paired J U V) (hi : Invariant P) :
    CompactReturn (σ, V) m P ↔ MayReturn D (σ, U) J P :=
  Proofs.returns_iff h p hi

/-- Possible divergence, including a bottom thread, with no fairness assumption. -/
theorem diverges_iff (h : Related D J m) (p : Paired J U V) :
    RPoolDiverges (l.machine A) (σ, V) m ↔ Diverges D (σ, U) J :=
  Proofs.diverges_iff h p

/-- A reachable fault suppresses even the successful outcomes of other runs. -/
theorem outR_none_iff (h : Related D J m) (p : Paired J U V) :
    outR (l.machine A) (σ, V) m = none ↔ Faults D (σ, U) J :=
  Proofs.outR_none_iff h p

/-- On safe programs, the inner `none` means divergence. Return predicates
are well-defined on the scheduler's nominal result classes. -/
theorem outR_observations {O : Set (Option (Res A (X × Mem A)))}
    (h : Related D J m) (p : Paired J U V) (ho : outR (l.machine A) (σ, V) m = some O) :
    (∀ f K, Reaches D (σ, U) J f K → ¬Fault f K) ∧
    (none ∈ O ↔ Diverges D (σ, U) J) ∧
    ∀ P, Invariant P →
      ((∃ B x n, some (Res.mk B (x, n)) ∈ O ∧ P x (RAV.erase n)) ↔ MayReturn D (σ, U) J P) :=
  Proofs.outR_observations h p ho

/-! ## Building the correspondence -/

omit [DecidableEq A] [Infinite A] in
/-- Combine with `RAF.initial` at a zero-view program entry. -/
theorem paired_init : Paired J (.init .zero) (.init .zero) :=
  Proofs.paired_init

/-- Agreement of the archive's last data values with the heap seen by logical actions. -/
theorem records_erase (h : Related D J m) : records J (RAV.erase m) :=
  Proofs.records_erase h

/-- No choice of fresh names is required to compare immediate faults. -/
theorem fault_here (h : Related D J m) (p : Paired J U V) :
    RPoolFault (l.machine A) (σ, V) m ↔ Fault (σ, U) J :=
  Proofs.fault_here h p

/-- Avoid the finite reserve by permuting a successor of the very same source. -/
theorem freshen (st : RPoolStep (l.machine A) c m B f n) (D : Finset A) :
    ∃ π : FinPerm A, Disjoint (B.map π.toEmbedding) D ∧
      RPoolStep (l.machine A) c m (B.map π.toEmbedding) (π • f) (π • n) :=
  Proofs.freshen st D

/-- Exact control and binder names lift when the new names avoid the reserve. -/
theorem expand_step (h : Related D J m) (p : Paired J U V) (hd : Disjoint B D)
    (st : RPoolStep (l.machine A) (σ, V) m B (τ, V') n) :
    ∃ K U', Step D (σ, U) J B (τ, U') K ∧ Related (reserve D B σ) K n ∧ Paired K U' V' :=
  Proofs.expand_step h p hd st

/-- Conversely, a reference step always compresses with the same control and names. -/
theorem compress_step (h : Related D J m) (p : Paired J U V)
    (st : Step D (σ, U) J B (τ, U') K) :
    ∃ n V', RPoolStep (l.machine A) (σ, V) m B (τ, V') n ∧
      Related (reserve D B σ) K n ∧ Paired K U' V' :=
  Proofs.compress_step h p st

/-- Every successful reference prefix gives a prefix of the actual RAV pool. -/
theorem compress_run (run : Reaches D c J f K) (h : Related D J m) (p : Paired J c.2 V) :
    ∃ E n V', RPoolReaches (l.machine A) (c.1, V) m (f.1, V') n ∧ Related E K n ∧ Paired K f.2 V' :=
  Proofs.compress_run run h p

end SSA.RAF.Program
