module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
public import Silmaril.SSA.CASWinners.Ownership.Thms
import Silmaril.Proofs.Machine.MemInterface.V2.Sail.CASWinners.Updates

/-! Sail word comparison for §§6 and 7.1 of Neel Krishnaswami’s
`notes/concurrent/ra/cas.md` in *ssa-v2*. -/

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASWinners

open Silmaril.X86.MemoryModel.Tso
open AtomicWord
open CASStage
open Futex (Addr Word readWord)
variable {a : Addr} {m n p : Mem} {w d c old prev : Word}

/-- Exactly one comparison succeeds iff the shared word initially matches
and the first write changes it. Apply to SC, TSO and RA via their update lemmas.
This counts comparisons, independently of x86 writeback on mismatch. -/
theorem two_comparisons
    (first : Update m ⟨a, .cas w, d⟩ old n) (second : Update n ⟨a, .cas w, c⟩ prev p) :
    (old = w ↔ prev ≠ w) ↔ readWord m a = some w ∧ d ≠ w :=
  Proofs.two_comparisons first second

open _root_.SSA.Nom (Nominal)
open _root_.SSA.RAV.Atomic (CMem LockFam VAssn)
open _root_.SSA.CASWinners (Exclusive Owns)
variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : SSA.RAV.RSem A (CMem A Fam) Fml} {app : Fam → SSA.Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {V : SSA.RA.View A}
    {s : SSA.RAV.Mem A} {h : SSA.RAV.Hist A}

/-- Agreement with the last value suffices, even for a stale SSA observer. -/
theorem owner_word (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V s) (paired : Agrees a l m s h) :
    readWord m a = some 1 :=
  Proofs.owner_word L mono ex own paired

/-- The mapped binary comparison succeeds. This CAS has acquire ordering on
success. Sail's release unlock uses exchange and also handles the contended 2. -/
theorem owner_comparison (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V s) (paired : Agrees a l m s h)
    (step : Update m ⟨a, .cas 1, 0⟩ old n) : old = 1 ∧ readWord n a = some 0 := by
  have eq := Option.some.inj (step.1.symm.trans (owner_word L mono ex own paired))
  subst old
  exact ⟨rfl, step.after⟩

end Silmaril.Machine.MemInterface.V2.Sail.CASWinners
