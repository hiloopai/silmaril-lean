module

public import Silmaril.SSA.KrishnaswamiDec16.Compatibility.Total.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Sched.Thms

/-!
# Deadlock-sensitive outcomes of a release–acquire pool

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/refinement.md` §§4.7, 4.14.
This extension uses his `outR`, scheduler and SC `Machine.outPlus`.
See `docs/ssa/ssa-v2/comparisons/closed-over-plus.md`.
-/

@[expose] public section

namespace SSA.Refinement.ClosedOverPlus

open Nom SepAlg Pool RAV
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W Mem X : Type} [NomSepAlg A W] [NomSepAlg A Mem] [Nominal A X]
  {M : Machine A S W}

/-- Give every legacy outcome its own tag and include deadlock exactly when possible. -/
def withDeadlock {α : Type} (O : Set α) (blocked : Prop) : Set (Option α) :=
  {o | (∃ r ∈ O, o = some r) ∨ (blocked ∧ o = none)}

/-- The outer `none` masks every run when a fault is possible. Inside a nonfaulting
set, `none` is deadlock, `some none` divergence and `some (some r)` a nominal exit. -/
noncomputable def outRPlus (MR : Machine A (S.withView A) Mem)
    (c : St A S X × Views A) (m : Mem) : Option (Set (Option (Option (Res A (X × Mem))))) :=
  (outR MR c m).map fun O => withDeadlock O (RPoolDeadlocks9BA MR c m)

/-- Keep every tag and erase only the history memory in a bound exit. -/
noncomputable def erased (R : Over M Mem) (c : St A S X × Views A) (m : Mem) :
    Option (Set (Option (Option (Res A (X × W))))) :=
  (outRPlus R.MR c m).map fun O => Option.map (Option.map R.eraseRun) '' O

variable {F : Type} [Nominal A F]

/-- Start the annotated main alone, with view V. Forget thread annotations only. -/
noncomputable abbrev closed (R : Over M Mem) (c : Tree (thrSigF A F S).R X)
    (V : RA.View A) (m : Mem) :=
  erased R (St.init (Tree.forget c), Views.init V) m

end SSA.Refinement.ClosedOverPlus
