module

public import Silmaril.SSA.Refinement.BaseProgress.Thms
public import Silmaril.SSA.Refinement.BaseProgress.Allocation.Defs
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
import Silmaril.Proofs.SSA.Refinement.BaseProgress.Allocation

/-!
# A nonblocking infinite run with fresh names

Independent example for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.4, 4.8 and his SC heap
in `lean/SSA/SC/Std/Model.lean`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.BaseProgress

open Nom Pool SSA.Std
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {D : Finset A} {p : Part A (Heap A) F}
  {v : Val A}

/-- Even the triple with no allowed returns or stops holds. -/
theorem allocLoop_valid (hv : supp v ⊆ D) :
    ValidRuns (mach A) sem (fun _ => ∅) (fun _ => ∅) D (Tree.thrF (allocLoop v)) p :=
  Proofs.allocLoop_valid hv

/-- I0 holds for the standard heap. The loop avoids joint deadlock
at every endpoint of every permitted observer. -/
theorem allocLoop_avoids (hv : supp v ⊆ D) :
    NoFault.Avoids (mach A) sem {Observations.dead} (fun _ => ∅) D (Tree.thrF (allocLoop v)) p :=
  avoids (fun a _ e => Set.not_nonempty_empty (step_nonempty a e)) (RunOrder.domain (allocLoop_valid hv))

variable {T : Tbl A (Heap A) F} {t : A} {o : Option F}
  {E : Pool.Env A (Heap A) F PUnit} {q : E.Q}

/-- A real internal step strictly enlarges the reservation, keeps the
table, tokens and observer state, and reestablishes fit for the next round. -/
theorem allocLoop_step (hv : supp v ⊆ D)
    (fit : Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) p o) (E.part q)) :
    ∃ K h, D ⊂ K ∧
      (sys (mach A) sem E).step (D, Cfg.one T t (Tree.thrF (allocLoop v)) p o, q)
        (K, Cfg.one T t (Tree.thrF (allocLoop v)) (h, p.2) o, q) ∧
      Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) (h, p.2) o) (E.part q) :=
  Proofs.allocLoop_step hv fit

/-- Autonomous divergence by repeated internal allocation. The prefix
has length zero. The coinductive witness never needs the bottom case. -/
theorem allocLoop_divAt (hv : supp v ⊆ D)
    (fit : Fits sem (Cfg.one T t (Tree.thrF (allocLoop v)) p o) (E.part q)) :
    DivAt (mach A) sem E D (Cfg.one T t (Tree.thrF (allocLoop v)) p o) q q :=
  Proofs.allocLoop_divAt hv fit

/-- An idle observer and an empty table give an actual named, fitting
start from the empty part. Totality on runs fails there. -/
theorem allocLoop_not_total (hv : supp v ⊆ D) :
    ¬ NoFault.RunTotal (mach A) sem Set.univ (fun _ => ∅) D (Tree.thrF (allocLoop v))
      (SepAlg.emp, SepAlg.emp) :=
  Proofs.allocLoop_not_total hv

end SSA.Refinement.BaseProgress
