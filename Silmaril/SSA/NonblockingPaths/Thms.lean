module

public import Silmaril.SSA.NonblockingPaths.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
import Silmaril.Proofs.SSA.NonblockingPaths.Nonblocking
import Silmaril.Proofs.SSA.NonblockingPaths.Names

/-!
# Same-path nonblocking in Neel Krishnaswami's concurrent SSA

New proofs of the path argument in `Thread/PsiNb` for §5.8 and L3(a).
See the nonblocking paths comparison and `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.NonblockingPaths

open Nom SepAlg Machine

section History

variable {A W : Type u} {E : Env A W} [MulAction (FinPerm A) E.Q] {G : Finset A}

/-- No names of future moves have to be known initially. -/
theorem start_supported {q : E.Q} (hs : Supports (↑G : Set A) q) :
    Supports (↑G : Set A) (show (history E).Q from (q, [])) :=
  Proofs.start_supported hs

theorem history_named [DecidableEq A] [NomSepAlg A W] (hn : E.Named G) : (history E).Named G :=
  Proofs.named hn

end History

section Segments

variable {A W X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D B N : Finset A} {c d : Tree S.R X}
  {h h' : W} {q q' : E.Q} {path : List (Move E)}

/-- The accumulated environment names are fixed by the path. -/
theorem Runs.names_eq (r : Runs M E D c h q path B N d h' q') : names path = N :=
  Proofs.names_eq r

theorem Runs.forget (r : Runs M E D c h q path B N d h' q') : M.ARuns E D c h q B N d h' q' :=
  Proofs.forget r

/-- Erasing the move list recovers exactly the original runs. -/
theorem aruns_iff :
    M.ARuns E D c h q B N d h' q' ↔ ∃ path, Runs M E D c h q path B N d h' q' :=
  ⟨Proofs.annotate, fun ⟨_, r⟩ => r.forget⟩

/-- For any previous history, the new entries determine the path. -/
theorem runs_history_iff (past : List (Move E)) :
    Runs M E D c h q path B N d h' q' ↔
      M.ARuns (history E) D c h (q, past) B N d h' (q', past ++ path) :=
  Proofs.runs_iff past

theorem Ends.forget (e : Ends M E D c h q path N q') : M.AEnds E D c h q q' :=
  Proofs.forget_end e

/-- Both exit and stationary divergence project from the lifted observer.
No equivariance assumption on the machine is needed. -/
theorem ends_history_iff (past : List (Move E)) :
    Ends M E D c h q path N q' ↔
      names path = N ∧ M.AEnds (history E) D c h (q, past) (q', past ++ path) :=
  Proofs.ends_iff past

/-- Quantification over all named environments suffices even when
different paths reach the same state of a particular environment. -/
theorem nbAt_iff : M.NbAt D c h ↔ AlongPaths M D c h := Proofs.nbAt_iff

/-- Rewrite the predicate even under `PiSafe`, for every segment of a typing. -/
theorem psiNb_eq : M.psiNb = nonblocking M := Proofs.psiNb_eq

/-- The finite coverage implication of §5.8 in any compatible frame. -/
theorem ends_of_psiNb [MulAction (FinPerm A) E.Q] {G : Finset A} {g w : W}
    (nb : M.psiNb X D c h) (hj : Join h g w)
    (le : D ∪ supp w ⊆ G) (hn : E.Named G) (hs : Supports (↑G : Set A) q) (hf : E.Fits w q)
    (r : Runs M E G c w q path B N d h' q') : Ends M E G c w q path N q' :=
  nbAt_iff.mp (nb g w hj).2 E G q q' le hn hs hf path B N d h' r

/-- The pinned return, frame, bind and loop laws apply to exact paths. -/
theorem segLaws (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 A W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (nonblocking M) := by
  rw [← psiNb_eq]
  exact segLaws_nb hE hI hW hP

end Segments

section Names

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D G B N : Finset A} {c : Tree S.R X} {x : X}
  {h g w w' : W} {q q' : E.Q} {path : List (Move E)}

/-- The name clause holds for every exit along the path. Strip the fixed
frame as well as the moving observer. Only thread names enlarge the bound. -/
theorem framed_exit_names (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hs : Supports (↑D : Set A) c) (hn : M.psiNb X D c h) (hj : Join h g w)
    (le : D ∪ supp w ⊆ G) (r : Runs M E G c w q path B N (Tree.ret x) w' q') :
    Disjoint B (G ∪ N) ∧ ∃ h', Join h' g w' ∧ supp (x, h') ⊆ D ∪ supp h ∪ B :=
  Proofs.framed_exit_names hW hP hI hs hn hj le r

end Names

end SSA.NonblockingPaths
