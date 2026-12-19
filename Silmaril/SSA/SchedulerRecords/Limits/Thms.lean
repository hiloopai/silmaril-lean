module

public import Silmaril.SSA.SchedulerRecords.Limits.Defs
public import Silmaril.SSA.SchedulerRecords.Thms
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.RuleCorrespondence.Heap
import Silmaril.Proofs.SSA.SchedulerRecords.Swap
import Silmaril.Proofs.SSA.SchedulerRecords.Mixed
import Silmaril.Proofs.SSA.SchedulerRecords.Weaken
import Silmaril.Proofs.SSA.SchedulerRecords.Types

/-! # Limits of uniform resolution and opening scheduler equations

Independent results for Neel Krishnaswami's base calculus with two choices of equation table.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Limits
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler BaseStructure

/-- No premises on the input heap, including the empty heap. -/
theorem total (s : Bool) : Proven (.lab .tot (exit ℕ []) (twice s) allInputs) := Proofs.total s

/-- Both constant reply sequences pass even the syntactic test. -/
theorem both (b : Bool) :
    Proven (.eqLab (exit ℕ []) (resolve b (twice false)) (resolve b (twice true)) allInputs) :=
  Proofs.both b

/-- Different replies expose a different return bit. -/
theorem disagree : ¬ AgreeLab (twice false) (twice true) allInputs := Proofs.disagree

theorem reject (L : LTyR (model ℕ) [] Exit) : ¬ Proven (.eqLab L (twice false) (twice true) allInputs) :=
  fun h => disagree (SchedulerRecords.Proofs.sound h).2.2

/-- A separate pair of programs makes just one explicit choice. -/
theorem stable (n : ℕ) (s : Bool) : Stable (handler n s) := Proofs.stable n s

/-- Syntactic weakening still fails for the complete scheduled program. -/
theorem opening (n : ℕ) (φ : Fx) :
    Proven (comparison n φ) ∧ ¬ Proven (wk Addr (comparison n φ)) := Proofs.opening n φ

/-- Even after weakening, the comparison passes the semantic test in
every frame before and after each uniform resolution. -/
theorem tests (n : ℕ) (φ : Fx) :
    (wk Addr (comparison n φ)).Valid ∧ ∀ b, (resolveJudg b (wk Addr (comparison n φ))).Valid :=
  Proofs.tests n φ

/-! ## The heap table can exchange two physical replies -/

open RuleCorrespondence
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)

theorem ordered_total (last : Bool) :
    Proven (.lab .tot (exit ℕ []) (asks (pick last)) allInputs) := Proofs.ordered_total last

/-- Commuting two independent scheduler instructions renames the
variable in the return. -/
theorem swap : H (.eqLab (exit ℕ []) (asks (pick false)) (asks (pick true)) allInputs) := Proofs.swap

/-- Binding different replies in the same order on the two sides
destroys agreement, already on the empty heap. -/
theorem ordered_failure (b c : Bool) (h : b ≠ c) :
    ¬ AgreeLab (bindReplies b c (pick false)) (bindReplies b c (pick true)) allInputs :=
  Proofs.ordered_failure b c h

/-- There is no general specialization by a mixed pair of replies,
even for two head queries and these unrestricted exits. -/
theorem no_ordered_test (b c : Bool) (h : b ≠ c) :
    ¬ (∀ r s, H (.eqLab (exit ℕ []) (asks r) (asks s) allInputs) →
      H (.eqLab (exit ℕ []) (bindReplies b c r) (bindReplies b c s) allInputs)) :=
  fun test => ordered_failure b c h (base_sound (test _ _ swap)).2.2

end SSA.SchedulerRecords.Limits
