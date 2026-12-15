module

public import Silmaril.SSA.Krishnaswami.Conc.EffStd.Thms
public import Silmaril.SSA.Krishnaswami.Thread.World.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/Closed.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# A typed closed program (notes/concurrent/theorems.md T1′)

A closed program is a region in the empty context with one exit.  If it is typed from `P` to the
stoup `(x : A) ⇒ Q`, then the scheduler started with its tree has the triple from the states of `P`
to the states of `Q`: no run faults, and at an exit every thread has ended and the main thread has
a part of `Q`.  In the total mode the triple is total: also no run is infinite and no run ends in a
deadlock.

* `exitPost Q o`: the postcondition of the main thread, whose part has the obligation token `o`, in
  the partial mode.  `CValidReg.run_triple`: the theorem for a valid region.  `CDerOn.run_triple`:
  the theorem for a judgement derivable without the rules `eq-effect`, with no hypothesis on
  equality.  `CDer.run_triple`: the theorem for a derivable judgement, from an equality of thread
  trees that satisfies the laws that are not laws of threads and keeps the predicates of effects
  (`CDer.valid_std`).
* `exitPostT Q`: the postcondition of the main thread in the total mode.
  `CValidRegT.run_tripleTotal`, `CDerOn.run_tripleTotal`, `CDer.run_tripleTotal`: the theorem in the
  total mode.
* The theorems are for the machine of threads `I.Mt` (`Conc/Mach.lean`), where a ghost step that no
  typed term has faults.  `CDerOn.run_triple_model`, `CDerOn.run_tripleTotal_model`,
  `CDer.run_triple_model`, `CDer.run_tripleTotal_model`: the same for the machine `I.M` with every
  ghost step, since a tree that does not fault in the first has the same runs in the second
  (`Machine.Sub.triple`).

The main thread has the obligation token `obs(⊤, ∅)`.  In the partial mode it ends with some
lockset.  In the total mode it ends with no lock: the stoup is `(x : A) ⇒ obs(⊤, ∅) ∗ Q`.  The trees of
the scheduler have no formula: the tree of the program is `Tree.forget` of its denotation.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I}

/-- The postcondition of the main thread of a closed program: at the exit `x` its part, with the
token `o` at some lockset, is in `Q` at `x`. -/
def exitPost {A : S.Ty} (Q : CAssn T [A]) (o : Obs) : Set (I.ty A × Part 𝔸 W T.Fml) :=
  {y | ∃ O' : Finset ℕ,
    ((y.2, o.set O') : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])}

/-- The postcondition of the main thread of a closed program in the total mode: at the exit `x` its
part, with no token, is in `Q` at `x`. -/
def exitPostT {A : S.Ty} (Q : CAssn T [A]) : Set (I.ty A × Part 𝔸 W T.Fml) :=
  {y | ((y.2, Obs.none) : LPart 𝔸 W T.Fml) ∈ Q.sat ((PUnit.unit, y.1) : I.env [A])}

end Ref

end SSA
