module

public import Silmaril.Machine.PthreadCSL.Fragment
import Silmaril.Proofs.Machine.PthreadCSL.Projection

/-! # Finite ownership histories on SC, TSO and release/acquire -/

public section

namespace Silmaril.Machine.PthreadCSL

open MemInterface.V2.Sail AtomicWord.WithFutex
open Silmaril.X86.MemoryModel.Tso
open Futex (Addr Word readWord)

variable {T : Type} [DecidableEq T] {a : Addr} {m n : Mem}
  {zs : List (Tick T)} {q : T → PC} {slots : Futex.Slots T}

theorem sc_projects (h : (run (AtomicWord.scModel T) id (fragment a).interleave).MTr
    ((fun _ => .start), m, Futex.empty) zs (q, n, slots)) : Projects a m zs q n :=
  Proofs.sc_projects h

theorem tso_projects {u : XState T}
    (h : (run (AtomicWord.tsoModel T) XState.memory (fragment a).interleave).MTr
      ((fun _ => .start), xembed m, Futex.empty) zs (q, u, slots)) :
    Projects a m zs q u.memory :=
  Proofs.tso_projects h

theorem ra_projects {s u : RA.State T}
    (h : (run (AtomicWord.raModel T) RA.finalMem (fragment a).interleave).MTr
      ((fun _ => .start), s, Futex.empty) zs (q, u, slots)) :
    Projects a (RA.finalMem s) zs q (RA.finalMem u) :=
  Proofs.ra_projects h

end Silmaril.Machine.PthreadCSL
