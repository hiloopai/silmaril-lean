module

public import Silmaril.SSA.PoolScripts.Defs

/-!
# Source runs for script offers

Independent Silmaril work on Neel Krishnaswami's *ssa-v2*,
notes/concurrent/refinement.md §4.15 (T1–T3).
-/

@[expose] public section

namespace SSA.ScriptOffers

open Nom Pool PoolScripts
open scoped ProdAlg
universe u
variable {A W F X Y : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X] [Nominal A Y]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Ret k)]

/-- A marked source run recorded one environment move at a time.
The witness keeps the actual states and knowledge at each boundary.
The selected steps between two boundaries need not have bounded length. -/
structure Trace (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Pool.Env A W F X) (w : Script A W F X)
    (xs : ℕ → Core A S W F X) (q : ℕ → E.Q) : Prop where
  live : ∀ i, w.active i
  marks : w.marked
  frame : ∀ i, w.frame i = E.part (q i)
  pass : ∀ i, Pass M sem (xs i) (w.frame i) (w.line i) (xs (i+1)) (w.frame (i+1))
  move : ∀ i, let l := w.line i
    E.move (q i) l.made l.learnt l.label (l.outside.getD false) (q (i+1))

/-- Project only the value of a collected result. All tokens,
parts, node labels, made and learnt sets and marks are retained. -/
def mapLabel (f : X → Y) : MvLbl A W F X → MvLbl A W F Y
  | .quiet => .quiet
  | .node l => .node l
  | .cont s x p o => .cont s (f x) p o

def project (f : X → Y) (w : Script A W F X) : Script A W F Y :=
  ⟨w.frame, fun i => ⟨(w.line i).made, (w.line i).learnt, mapLabel f (w.line i).label,
    (w.line i).outside⟩, w.active⟩

end SSA.ScriptOffers
