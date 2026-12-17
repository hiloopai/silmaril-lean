module

public import Silmaril.SSA.AcquireChoice.Defs
import Silmaril.Proofs.SSA.AcquireChoice.Laws

/-!
# Pointwise total correctness fails under acquisition and sequencing at one input

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/total-runs.md` §10.2 X5(c)–(d),
revision `aa55df56b101537cecd84b3411535fad12ca07fb`. This independent proof uses
the designated standard SC heap with a **custom** thread formula admitting two
incompatible deliveries. It leaves the question for the standard formula grammar open.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/acquire-choice.md`.
-/

public section

namespace SSA.Pool.AcquireChoice

open Nom SepAlg
open scoped Pointwise ProdAlg

noncomputable section

variable {k i t : ℕ} {D : Finset ℕ}

/-! ## One physical input, two fitting worlds -/

/-- Both observations of the same input can be made above any finite reservation. -/
theorem both_starts (k i t : ℕ) (D : Finset ℕ) :
    ∃ U, D ⊆ U ∧ ∀ b, Start (Observer (frame k i b)) U (table k i b) t (start k i) none .unit :=
  Proofs.both_starts k i t D

/-- A fit in either world, for any code of the principal. -/
theorem fits (ne : k ≠ i) (b : Bool) (c : Code) :
    FitsAt sem (pool k i t b c) (frame k i b) (whole k i b) :=
  Proofs.fits ne b c

/-- The actual acquire step has the same residual tree and learned names in both worlds. -/
theorem delivery (ne : k ≠ i) (b : Bool) :
    Step machine sem (pool k i t b (subject k i)) (frame k i b) t ∅ {i}
      (Cfg.one ((table k i b).lkIns k (gate i, .held)) t (rest k i) (held k i b) none) :=
  Proofs.delivery ne b

/-- The physical parts delivered by these two steps differ. -/
theorem held_ne (ne : k ≠ i) : held k i false ≠ held k i true :=
  Proofs.held_ne ne

/-- In the low world the stationary observer holds the inner lock. -/
theorem subject_stuck (ne : k ≠ i) :
    StuckAt machine sem (Observer (frame k i false)) D (pool k i t false (subject k i)) .unit .unit :=
  Proofs.subject_stuck ne

/-! ## Total witnesses after delivery -/

/-- With the half share, the continuation meets the strict level test. -/
theorem low_total (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    machine.SafeDTotRev True sem lvl (post k i) (fun _ _ => ∅)
      D (rest k i) (held k i false) 2 {1} :=
  Proofs.rest_safe ne hk hi' false (fun _ => rfl)

/-- With the whole share, releasing the outer lock immediately is total. -/
theorem high_total (ne : k ≠ i) (hk : k ∈ D) :
    machine.SafeDTotRev True sem lvl (post k i) (fun _ _ => ∅)
      D (finish k) (held k i true) 2 {1} :=
  Proofs.finish_safe ne hk true subset_rfl

/-- Krishnaswami’s whole-lock equation cancels the inner acquire and release on runs. -/
theorem high_equiv (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    EquivRet machine sem D (rest k i) (finish k) (held k i true) :=
  Proofs.high_equiv ne hk hi'

/-- The whole subject satisfies the revised partial safety judgment. -/
theorem subject_partial (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    machine.SafeDTotRev False sem lvl (post k i) (fun _ _ => ∅)
      D (subject k i) (start k i) 2 ∅ :=
  Proofs.subject_partial ne hk hi'

/-! ## The single-input obstruction -/

/-- No upper tree at this part has the total triple, at any ceiling. The initial lockset is
empty. The return post restores the part and empties the lockset. The stop post is empty. -/
theorem no_upper (ne : k ≠ i) {w : Code} {m : WithTop ℕ}
    (le : LeRet machine sem D (subject k i) w (start k i)) :
    ¬ machine.SafeDTotRev True sem lvl (post k i) (fun _ _ => ∅) D w (start k i) m ∅ :=
  Proofs.no_upper ne le

/-- Further finite reservations do not help. -/
theorem not_below (ne : k ≠ i) (D : Finset ℕ) (m : WithTop ℕ) :
    ¬ SC.Pool.TotBelow machine sem lvl (post k i) D (subject k i) (start k i) m ∅ :=
  Proofs.not_below ne D m

/-- The total one-step clause with pointwise successors holds, but pointwise totality fails. -/
theorem acquire_counterexample (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    machine.SafeDTFRev True sem lvl (fun Q _ => SC.Pool.TotBelow machine sem lvl Q)
      (post k i) (fun _ _ => ∅) D (subject k i) (start k i) 2 ∅ ∧
    ¬ SC.Pool.TotBelow machine sem lvl (post k i) D (subject k i) (start k i) 2 ∅ :=
  Proofs.acquire_counterexample ne hk hi'

/-! ## The holding-level rules and a typed subject -/

/-- The acquire precondition denotes just the specified holding. -/
theorem pre_iff (k i : ℕ) (q : Holding) : q ∈ pre.sat (env k i) ↔ q = initial k i :=
  Proofs.pre_iff k i q

/-- The continuation assertion denotes exactly the two deliveries with the same token. -/
theorem after_iff (ne : k ≠ i) (q : Holding) :
    q ∈ after.sat (env k i) ↔ ∃ b, q = middle k i b :=
  ⟨Proofs.after_mem ne, fun ⟨b, eq⟩ => eq.symm ▸ Proofs.middle_mem ne b⟩

/-- The first stage is pointwise safe for the two-case intermediate post. -/
theorem first_lifted (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    pointwise.safe (mid k i) D (first k) (initial k i) :=
  Proofs.first_lifted ne hk (by rw [Proofs.supp_start]; simp [Finset.insert_subset_iff, hk, hi'])

/-- Each admitted holding supplies a pointwise total witness and validity on runs. -/
theorem rest_lifted (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) (b : Bool) :
    pointwise.safe (returns k i) D (rest k i) (middle k i b) :=
  Proofs.rest_lifted ne hk hi' b

/-- The sequencing conclusion has exactly the tree tested by acquisition. -/
theorem bind_subject (k i : ℕ) : (first k).bind (fun _ => rest k i) = subject k i :=
  Proofs.bind_subject k i

/-- Failure of the actual total acquire law in this thread model. -/
theorem not_acquire : ¬ (Ref.scTotBelow threads).Acquire True :=
  Proofs.not_acquire

/-- Failure of the actual sequencing law in this thread model. -/
theorem not_seq : ¬ (Ref.scTotBelow threads).Seq :=
  Proofs.not_seq

/-- The counterexample tree is the denotation of a typed concurrent region. -/
theorem den_program (k i : ℕ) : program.den (env k i) = subject k i :=
  Proofs.den_program k i

/-- Hereditary and pointwise total correctness differ even on the same denotable program,
holding and postcondition. -/
theorem separation (ne : k ≠ i) (hk : k ∈ D) (hi' : i ∈ D) :
    (Ref.scTotCl threads).safe (returns k i) D (program.den (env k i)) (initial k i) ∧
      ¬ (Ref.scTotBelow threads).safe (returns k i) D (program.den (env k i)) (initial k i) :=
  Proofs.separation ne hk hi'

end
end SSA.Pool.AcquireChoice
