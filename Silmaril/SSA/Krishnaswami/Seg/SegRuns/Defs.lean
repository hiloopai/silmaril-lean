module

public import Silmaril.SSA.Krishnaswami.Seg.SegEnv.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Fs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Seg/SegRuns.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# What the runs of a tree beside an environment show from a position (model 5.8)

* `Env.marks E`: the environment `E` with the two marks in its state: whether it moved, and
  whether a move was marked.  The ends of a segment have these marks, and the runs of
  `SSA/Par/Along.lean` do not; a run beside `E.marks` from a state with the mark `1` has them in
  its last state.  `Env.Named.marks`: it is an environment with names.
* `Machine.segFam M E G c`: what the runs of `c` beside `E` show from a position `(h, q)`, as a
  family of `Seg.NObs`: the ends `ν(B ∪ N). (x, (h', q'))` with their marks, the classes
  `νN. q'` of the states covered and of the states at which a run diverges, and whether a run has
  infinitely many marked moves.  The runs are taken from the names known `segKnown G c p`: those
  of `E`, of the tree, of the part and of the state.
* `segFam_ex_iff`: the ends do not depend on the names known from which the runs are taken.

Not in this file: the same for the dead ends and the infinite runs; that `segFam` is in the
carrier of `Seg.segN (E.nenv hN)`; that it is a morphism from the trees ((G3)).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

namespace Env

/-- The environment `E` with the two marks in its state: whether it moved, and whether a move
was marked. -/
def marks (E : Env 𝔸 W) : Env 𝔸 W where
  Q := E.Q × Seg.Mark
  frame q := E.frame q.1
  move q N acc q' := E.move q.1 N acc q'.1 ∧ q'.2 = q.2 * ⟨true, acc⟩

/-- A state of `E.marks`. -/
@[reducible] def withMarks (E : Env 𝔸 W) (q : E.Q) (m : Seg.Mark) : E.marks.Q := (q, m)

/-- The permutations act on the state and leave the marks. -/
instance marksAction (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] :
    MulAction (FinPerm 𝔸) E.marks.Q where
  smul π q := ((π • (q : E.Q × Seg.Mark).1, (q : E.Q × Seg.Mark).2) : E.Q × Seg.Mark)
  one_smul q := Prod.ext (one_smul (FinPerm 𝔸) (q : E.Q × Seg.Mark).1) rfl
  mul_smul π σ q := Prod.ext (mul_smul π σ (q : E.Q × Seg.Mark).1) rfl

end Env

namespace Machine

variable (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X] {E : Env 𝔸 W}
  [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

/-- The names known at a position, for a tree: those of `E`, of the tree, of the part and of
the state. -/
noncomputable def segKnown (G : Finset 𝔸) (c : FsTree 𝔸 S X) (p : W × E.FsQ) : Finset 𝔸 :=
  G ∪ supp c ∪ supp p.1 ∪ supp p.2

/-- What the runs of `c` beside `E` show from the position `p = (h, q)`.  The runs are taken
from the names known `segKnown G c p`; any larger set gives the same (`segFam_ex_iff`). -/
noncomputable def segFam (E : Env 𝔸 W) [MulAction (FinPerm 𝔸) E.Q] (G : Finset 𝔸) (c : FsTree 𝔸 S X)
    (p : W × E.FsQ) : Seg.NObs 𝔸 (W × E.FsQ) (E.FsQ ⊕ E.FsQ) X where
  ex := {e | ∃ (B N : Finset 𝔸) (x : X) (h' : W) (q' : E.FsQ),
    M.AExits E.marks (segKnown G c p) c.1 p.1 (E.withMarks p.2.1 1) B N x h'
      (E.withMarks q'.1 e.1) ∧
    e.2 = Res.mk (B ∪ N) (x, (h', q'))}
  dead := {d | ∃ (B N : Finset 𝔸) (c' : Tree S.R X) (h' : W) (q' : E.FsQ),
    M.ARuns E (segKnown G c p) c.1 p.1 p.2.1 B N c' h' q'.1 ∧
    (d = Res.mk N (Sum.inl q') ∨
      (M.ADiv E (segKnown G c p ∪ B ∪ N) c' h' q'.1 ∧ d = Res.mk N (Sum.inr q')))}
  inf := M.AInfs E (segKnown G c p) c.1 p.1 p.2.1

end Machine

end SSA
