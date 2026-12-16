module

public import Silmaril.SSA.RAPrograms.Thms
public import Silmaril.SSA.RAPrograms.Initialization.Defs
import Silmaril.Proofs.SSA.RAPrograms.Example
import Silmaril.Proofs.SSA.RAPrograms.Pending
import Silmaril.Proofs.SSA.RAPrograms.Private

/-!
# Private and exposed initializers in typed SSA programs

Neel Krishnaswami's `Std.prog1D16` initializes a cell before fork.
Silmaril's `exposure_distinguishes` shows why the absence of early reads
alone does not justify moving a parent write across fork.
-/

public section

namespace SSA.RAF.Program.Initialization

open Nom RAV SSA.Std
variable {A : Type} [DecidableEq A] [Infinite A] {T : sigD16.Ty}

/-! ## One private initializer, arbitrary typed continuation -/

theorem eager_no_early_read (n : ℕ) (r : Body A T) :
    NoEarlyRead (atLoc (eager n r)) :=
  Proofs.eager_no_early_read n r

/-- At an empty, single-threaded entry, folding a numeric write preserves
every predicate of the successor control, reserve, views and complete archive. -/
theorem eager_fold (n : ℕ) (r : Body A T)
    (Q : Finset A → Control .region A ((modelD16 A).ty T) × RAV.Views A → Archive A → Prop) :
    SplitMay (eager n r) Q ↔
      ∃ B f K, Step ∅ (start (region (folded n r))) (fun _ => .empty) B f K ∧
        Q (reserve ∅ B (start (region (folded n r))).1) f K :=
  Proofs.eager_fold n r Q

/-- An explicit private initializer preserves the possibility of a later fault. -/
theorem eager_faults_iff (n : ℕ) (r : Body A T) :
    SplitMay (eager n r) Faults ↔ RPoolFaults (overT A).MR (start (region (folded n r))) .empty :=
  (Proofs.eager_archive_faults n r).trans (region_agrees (folded n r)).faults.symm

/-- Exits of the explicit initializer match those of compact SSA up to renaming. -/
theorem eager_returns_iff (n : ℕ) (r : Body A T) {P : (modelD16 A).ty T → Heap A → Prop}
    (hi : Invariant P) :
    SplitMay (eager n r) (fun D c J => MayReturn D c J P) ↔ CompactReturn (start (region (folded n r))) .empty P :=
  (Proofs.eager_archive_returns n r P).trans ((region_agrees (folded n r)).returns P hi).symm

/-- The two finite initial reductions cannot introduce or remove a divergent run. -/
theorem eager_diverges_iff (n : ℕ) (r : Body A T) :
    SplitMay (eager n r) Diverges ↔ RPoolDiverges (overT A).MR (start (region (folded n r))) .empty :=
  (Proofs.eager_archive_diverges n r).trans (region_agrees (folded n r)).diverges.symm

/-- Even with related empty memories, a larger reserve can exclude an
exact allocation name that the compact pool can choose. -/
theorem reserved_name (n : ℕ) (r : Body A T) (x : A) :
    Related {x} (fun _ => .empty) .empty ∧
    (∃ c m, RPoolStep (overT A).MR (start (region (folded n r))) .empty {x} c m) ∧
    ¬∃ c J, Step {x} (start (region (folded n r))) (fun _ => .empty) {x} c J :=
  Proofs.reserved_name n r x

/-! ## Krishnaswami's fork, join, read and free -/

variable (A) in
theorem folded_joined : folded 0 (joined (A := A)) = prog1D16 := rfl

variable (A) in
/-- From the empty heap no schedule faults or diverges, by the program's CSL derivation. -/
theorem hidden_safe : ¬RPoolFaults (overT A).MR (start (hidden A)) .empty ∧
    ¬RPoolDiverges (overT A).MR (start (hidden A)) .empty :=
  Proofs.hidden_safe A

/-- Every compact exit has the specified result. -/
theorem hidden_result {B : Finset A} {x : Val A} {n : Mem A}
    (ex : RPoolExits (overT A).MR (start (hidden A)) .empty B x n) : x = .num 1 :=
  Proofs.hidden_result A ex

variable (A) in
/-- There is an actual exiting run. -/
theorem hidden_returns : CompactReturn (start (hidden A)) .empty (fun x _ => x = .num 1) :=
  Proofs.hidden_returns A

variable (A) in
/-- The same safety, divergence and return properties in the archive semantics. -/
theorem archive_hidden :
    ¬Faults ∅ (start (hidden A)) (fun _ => .empty) ∧
    ¬Diverges ∅ (start (hidden A)) (fun _ => .empty) ∧
    MayReturn ∅ (start (hidden A)) (fun _ => .empty) (fun x _ => x = .num 1) ∧
    ∀ x, MayReturn ∅ (start (hidden A)) (fun _ => .empty) (fun y _ => y = x) → x = .num 1 :=
  Proofs.archive_hidden A

/-! ## Moving the initializing write past fork -/

/-- Every prefix before the first data write excludes even a pending read request. -/
theorem delayed_no_early_read : NoEarlyRead (exposed (A := A)) :=
  Proofs.delayed_no_early_read

/-- For every address and positive marker time the parent can write first.
The faulting child then has an old view of a live, initialized cell. -/
theorem delayed_race (x : A) {a : ℕ} (ha : 0 < a) :
    AfterInit x (fun _ c K => StaleChild x c K ∧ Fault c K) {x} (entry exposed x a) (marked x a) :=
  Proofs.delayed_race x ha

theorem delayed_fault : SplitMay (delayed (A := A)) Faults :=
  Proofs.delayed_fault

variable (A) in
/-- Both split programs meet the early-read condition. Only the exposed one
admits a successful first write followed by a reachable fault. -/
theorem exposure_distinguishes :
    NoEarlyRead (atLoc (delayed (A := A))) ∧ NoEarlyRead (atLoc (eager 0 (joined (A := A)))) ∧
      SplitMay (delayed (A := A)) Faults ∧ ¬SplitMay (eager 0 (joined (A := A))) Faults :=
  ⟨delayed_no_early_read, eager_no_early_read 0 joined, delayed_fault,
    fun hf => (hidden_safe A).1 ((eager_faults_iff 0 joined).mp hf)⟩

end SSA.RAF.Program.Initialization
