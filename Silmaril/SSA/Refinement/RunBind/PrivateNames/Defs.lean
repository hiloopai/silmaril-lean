module

public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.Refinement.Outbox.Defs

/-! # The continuation's precondition on returned pairs

Neel Krishnaswami's *ssa-v2*, H3 and J4 at `5f29657e`.
See `docs/ssa/ssa-v2/comparisons/run-bind.md`. -/

@[expose] public section

namespace SSA.Refinement.RunBind

open Nom SepAlg Pool
open scoped ProdAlg

universe u

variable {A W F X Y : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y]
  (M : Machine A S W) (sem : F → Set (Part A W F))
  (Post : Finset A → Set (Y × Part A W F)) (Sp : Finset A → Set (Part A W F))
  (d : X → Tree (thrSigF A F S).R Y)

/-- The continuation can use all names reserved at the handoff. -/
def resumeAt (B : Finset A) : Set (X × Part A W F) :=
  {z | ValidRuns M sem Post Sp B (d z.1) z.2}

/-- The continuation can run knowing just the initial names and those
visible in the returned value and part. This is a fixed intermediate post. -/
def uniformPost (D : Finset A) : Set (X × Part A W F) :=
  {z | z ∈ resumeAt M sem Post Sp d (D ∪ supp z.1 ∪ supp z.2)}

end SSA.Refinement.RunBind
