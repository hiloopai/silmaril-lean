module

public import Silmaril.SSA.RunEffects.DetLoop.Defs
public import Silmaril.SSA.RunEffects.DetLoop.Exit
public import Silmaril.SSA.RunEffects.DetLoop.Prefix
import Silmaril.Proofs.SSA.RunEffects.DetLoop.Limit

/-!
Independent loop closure for **Neel Krishnaswami**'s SC run order.
An exiting bound is already sufficient. Otherwise a program that
releases the base part provides a common bound, even for infinite runs.
-/

public section

namespace SSA.RunEffects.DetLoop

universe u

open Nom SepAlg Pool
open scoped Pointwise ProdAlg

variable {A F W X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D : Finset A} {p : Part A W F} {E : Pool.Env A W F Y}
  {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {c : X → Tree (thrSigF A F S).R (Y ⊕ X)} {x : X}

variable [∀ k, Nominal A (S.Arg k)] [Nominal A Y] {b r : Tree S.R Y}

/-- Under nonblocking actions, a valid persistent base tree with neither a
fault nor an exit on the owned state is below any valid releasing tree. -/
theorem nonexit_le (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hb : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D b.thrF p)
    (hr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r.thrF p)
    (nf : ¬ M.Faults b p.1) (ne : ∀ B y h, ¬ M.Exits b p.1 B y h)
    (release : Releases M sem D p r) : LeRet M sem D b.thrF r.thrF p :=
  Proofs.nonexit_le hw hp h0 hb hr nf ne release

/-- A common nonexiting, releasing upper bound of all bottom cutoffs bounds
the valid loop, including divergence and infinite marked interaction. -/
theorem below_release (hw : NomSepAlg.W1 A W) (hp : Machine.Acts M.PersAct b)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (cuts : ∀ n, LeRet M sem D (Tree.cutOff c (fun _ => ⊥) n x) b.thrF p)
    (nf : ¬ M.Faults b p.1) (ne : ∀ B y h, ¬ M.Exits b p.1 B y h)
    (release : Releases M sem D p b) : LeRet M sem D (Tree.dagger c x) b.thrF p :=
  Proofs.below_release hw hp valid cuts nf ne release

/-- Determinacy of all bottom cutoffs gives determinacy of the valid loop
when a deterministic nonreturning release program exists. No common
reservation or witness for the cutoffs is required. -/
theorem of_cutoffs (hw : NomSepAlg.W1 A W) (hm : ∀ a, M.PersAct a) (he : M.Equivariant)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (hs : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))
    (vr : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D r.thrF p)
    (det : M.Det r {p.1}) (ne : ∀ B y h, ¬ M.Exits r p.1 B y h) (release : Releases M sem D p r)
    (valid : ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.dagger c x) p)
    (vc : ∀ n, ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) D (Tree.cutOff c (fun _ => ⊥) n x) p)
    (dc : ∀ n, Pool.DetR M sem D (Tree.cutOff c (fun _ => ⊥) n x) p) :
    Pool.DetR M sem D (Tree.dagger c x) p :=
  Proofs.of_cutoffs hw hm he h0 hs vr det ne release valid vc dc

end SSA.RunEffects.DetLoop
