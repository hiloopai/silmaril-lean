module

public import Silmaril.SSA.PoolScripts.Defs
public import Silmaril.SSA.Refinement.UniformReserve.History.Defs

/-!
# Two finite histories of a pool script

Silmaril definitions for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, “Unif at the pool”.
-/

@[expose] public section
namespace SSA.PoolScripts

universe u
open Nom Pool PoolTraces.History

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

/-- One literal read of a template. All reads carry the test's progress mark. -/
noncomputable def Script.readEvent (w : Script A W F X) (D : Finset A)
    (allow : FinPerm A → Prop) (i : ℕ) : Event (w.env D allow) :=
  ⟨w.atPos D i, (w.line i).made, (w.line i).label, true, w.atPos D (i+1)⟩

/-- Chronological visible prefix, before any renaming. -/
noncomputable def Script.history (w : Script A W F X) (D : Finset A)
    (allow : FinPerm A → Prop) (n : ℕ) : List (Event (w.env D allow)) :=
  (List.range n).map (w.readEvent D allow)

/-- Keep the entire observable event. The scheduler's learnt set remains
in the step witness of `Along`. -/
def eventOf {E : Pool.Env A W F X} (e : PoolTraces.Letter E) : Event E :=
  ⟨e.src, e.made, e.label, e.mark, e.dst⟩

/-- The whole pool's history skips sibling ticks, keeps even unmarked
ambient moves and uses the original label of a sibling collection. -/
def ambientHistory {E : Pool.Env A W F X} (es : ℕ → Option (PoolTraces.Letter E))
    (n : ℕ) : List (Event E) :=
  (List.range n).filterMap (fun i => (es i).map eventOf)

end SSA.PoolScripts
