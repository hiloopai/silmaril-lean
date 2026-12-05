module

public import Silmaril.Elf.Corpus.SqliteMaurer.Client.Defs
public import Silmaril.Process.Mt.Csl.Proc.Defs
import Silmaril.Proofs.Elf.Corpus.SqliteMaurer.ClientSafety

public section

namespace Silmaril.Elf.Corpus.SqliteMaurer.Client

open Silmaril.Elf.Corpus.SqliteMaurer
open Silmaril.Process Silmaril.Process.Mt
open Silmaril.Process.Mt.Csl (Race)
open Silmaril.Process.Mt.Csl.Proc (procT enc)
open Silmaril.X86 (Word)

variable {p : MaurerSqlite.Layout} {locks : MaurerSqlite.Mutexes} {sp : Nat → Word}
  {n : Nat} {C C' : Config} {A : MaurerSqlite.Config} {m₀ : Memory}

/-- Every concrete SC step stutters or advances Step 1, preserving the mapping
and writing only within the connection footprint. -/
theorem simulate_step (rel : Related p locks sp n C A) (image : Image p sp n C.ms)
    (binary : MtStep (X86.mtX (env p)) sc Prim.table MaurerSqlite.base C C') :
    ∃ A', MtReach (MaurerPGA.isa MaurerSqlite.size Unit) sc Prim.table MaurerSqlite.base A A' ∧
      Related p locks sp n C' A' ∧ C.ms.WritesWithin C'.ms (dbBytes p) ∧ Image p sp n C'.ms :=
  Proofs.Elf.Corpus.SqliteMaurer.Client.simulate_step rel image binary

theorem simulate_reach (initialImage : Image p sp n m₀)
    (run : MtReach (X86.mtX (env p)) sc Prim.table MaurerSqlite.base (initial p locks sp n m₀) C) :
    ∃ A, MtReach (MaurerPGA.isa MaurerSqlite.size Unit) sc Prim.table MaurerSqlite.base
      (MaurerSqlite.initial p locks n m₀) A ∧
      Related p locks sp n C A ∧ m₀.WritesWithin C.ms (dbBytes p) ∧ Image p sp n C.ms :=
  Proofs.Elf.Corpus.SqliteMaurer.Client.simulate_reach initialImage run

/-- The prepared clients, for any thread count, satisfy binary safety under
SC. CSL observes the mutable guard byte. The invariant separately validates
and frames the executable image, callbacks, GOT, and stack return words. -/
theorem binary_safety (initialImage : Image p sp n m₀)
    (run : MtReach (X86.mtX (env p)) sc Prim.table MaurerSqlite.base (initial p locks sp n m₀) C) :
    ¬ MtFault (X86.mtX (env p)) sc Prim.table C ∧
    ¬ Race (procT (X86.mtX (env p)) Prim.table MaurerSqlite.base) (enc (U := X86.mtX (env p)) Prim.table MaurerSqlite.base C) ∧
    (∀ t u, Critical C t → Critical C u → t = u) ∧
    (∀ w, frozen p sp n w → C.ms.bytes.get? w = m₀.bytes.get? w) ∧
    (∀ t c, C.th t = some ⟨.run c, none⟩ → c.core.rip = bodyTarget → MaurerSqlite.DbOpen p C.ms) ∧
    MaurerSqlite.DbSafe p C.ms :=
  Proofs.Elf.Corpus.SqliteMaurer.Client.binary_safety initialImage run

end Silmaril.Elf.Corpus.SqliteMaurer.Client
