module

public import Silmaril.SSA.ConcurrentAudit.Guess.Defs
import Silmaril.Proofs.SSA.ConcurrentAudit.Guess

/-! New evidence for Neel Krishnaswami's example motivating the naming
condition in `notes/concurrent/model.md` §5.10. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Guess

open SepAlg SSA.Std Pool

/-- Allocating first can return 1 after the environment guesses it. -/
theorem ends_before :
    Ends M (thr ℕ).sem observer {0, 2} (one before emp) false (done 1) true :=
  Proofs.ends_before

/-- Inhaling first cannot return 1 at any end, regardless of final part or initial knowledge. -/
theorem excludes_after (D : Finset ℕ) {σ : Cfg ℕ S (Heap ℕ) F ℕ} {q : observer.Q}
    (e : Ends M (thr ℕ).sem observer D (one after emp) false σ q)
    (p : Part ℕ (Heap ℕ) F) : σ.out.val 2 ≠ some (1, p) :=
  Proofs.excludes_after D e p

/-- In particular the other order cannot match the literal outbox. -/
theorem not_ends_after (D : Finset ℕ) :
    ¬ Ends M (thr ℕ).sem observer D (one after emp) false (done 1) true :=
  Proofs.not_ends_after D

/-- The example is excluded from the named pool comparison at the separating start. -/
theorem not_named : ¬ observer.Named {0, 2} :=
  Proofs.not_named

end SSA.ConcurrentAudit.Guess
