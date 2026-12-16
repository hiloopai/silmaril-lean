module

public import Silmaril.SSA.AtomicVisibility.Example.Defs
import Silmaril.Proofs.SSA.AtomicVisibility.Example

/-!
# A whole token regained by join

New client of Neel Krishnaswami's atomic RA pool (*ssa-v2*, concurrent
`ra/cas.md` §6). See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.AtomicVisibility.Example

open Nom SepAlg RAV RAV.Atomic
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {l : A}

/-- Krishnaswami's triple rules allow each thread one half. -/
theorem triple : Protocols.ATriple sem app ∅ (fun _ => {emp}) (program A) post :=
  Proofs.triple

/-- The initial good world has no atomic token or history. -/
theorem fits : Fits sem app (Atomic.retPost post) (fun _ => ∅) emp (start A) :=
  Proofs.fits

/-- A real allocation, fork, successful child CAS and join, choosing
fresh names as the world grows. The outcome has two distinct publications. -/
theorem schedule :
    ∃ (l : A) (B : Finset A) (v w : World A Unit (A ⊕ Unit) A),
      Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B w ∧
      Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B v ∧
      Edge sem app (Atomic.retPost post) (fun _ => ∅) emp v ∅ w ∧
      v.mem = w.mem ∧ (v.cfg.2.view Thr.main).ts l = 1 ∧ (w.cfg.2.view Thr.main).ts l = 2 ∧
      w.cfg.1.Done l ∧ w.mem.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩ :=
  Proofs.schedule

/-- At the end of every annotated execution the whole token has returned
to the parent and its view already covers the live physical history. -/
theorem regained {B : Finset A} {w : World A Unit (A ⊕ Unit) A}
    (path : Machine.Chain (Edge sem app (Atomic.retPost post) (fun _ => ∅) emp) (start A) B w)
    (done : w.cfg.1.Done l) :
    ∃ h, w.mem.val l = some ⟨h⟩ ∧ (w.data.pt Thr.main).1.2.val l = some (ACell.full () h.firstTs) ∧
      Visible l h (w.cfg.2.view Thr.main) :=
  Proofs.regained path done

/-- Every raw exit of this closed program has prior visibility. -/
theorem all_exits {B : Finset A} {V : RA.View A} {m : Mem A}
    (run : RPoolExitsV (Atomic.mach A) (start A).cfg (start A).mem B l V m) :
    ∃ h, m.val l = some ⟨h⟩ ∧ Visible l h V :=
  Proofs.all_exits run

/-- The very history used by the stale snapshot occurs in a real exit,
now with both messages visible to the parent. -/
theorem completes :
    ∃ (B : Finset A) (l : A) (V : RA.View A) (m : Mem A),
      RPoolExitsV (Atomic.mach A) (start A).cfg (start A).mem B l V m ∧
      m.val l = some ⟨CASDiscard.history l (.num 0) (.num 1)⟩ ∧
      V.ts l = 2 ∧ Visible l (CASDiscard.history l (.num 0) (.num 1)) V :=
  Proofs.completes

end SSA.AtomicVisibility.Example
