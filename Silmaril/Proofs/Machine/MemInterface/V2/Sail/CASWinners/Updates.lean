module

public import Silmaril.Machine.MemInterface.V2.Sail.CASStage.Thms
public import Silmaril.SSA.CASWinners.Ownership.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.CASWinners.Proofs

open Silmaril.X86.MemoryModel.Tso
open AtomicWord
open CASStage
open Futex (Addr Word readWord)
variable {a : Addr} {m n p : Mem} {w d c old prev : Word}

theorem two_comparisons
    (first : Update m ⟨a, .cas w, d⟩ old n) (second : Update n ⟨a, .cas w, c⟩ prev p) :
    (old = w ↔ prev ≠ w) ↔ readWord m a = some w ∧ d ≠ w := by
  have adj := first.adjacent second rfl
  rw [show readWord m a = some old from first.1, Option.some.injEq, adj]
  by_cases hit : old = w <;> simp [Cmd.next, Cmd.succeeds, hit]

open _root_.SSA.Nom (Nominal)
open _root_.SSA.RAV.Atomic (CMem LockFam VAssn)
open _root_.SSA.CASWinners (Exclusive Owns)

variable {A Fam Fml : Type} [DecidableEq A] [Infinite A] [Nominal A Fam] [Nominal A Fml]
    {sem : SSA.RAV.RSem A (CMem A Fam) Fml} {app : Fam → SSA.Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {q : ℚ} {l : A} {V : SSA.RA.View A}
    {s : SSA.RAV.Mem A} {h : SSA.RAV.Hist A}

theorem owner_word (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (own : Owns sem app Q J q l V s) (paired : Agrees a l m s h) :
    readWord m a = some 1 := by
  obtain ⟨H, loc, _, _, held, _⟩ := SSA.CASWinners.owner_history L mono ex own
  obtain ⟨e, _, v, data, enc⟩ := paired
  have same : h = H := congrArg SSA.Excl.val (Option.some.inj (e.symm.trans loc))
  have bits : encode (A := A) v = encode 1 := by rw [← enc, same, held]; rfl
  rwa [encode_injective bits] at data

end Silmaril.Machine.MemInterface.V2.Sail.CASWinners.Proofs
