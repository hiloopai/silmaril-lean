module

public import Silmaril.SSA.CASChoice.Denotation.Thms

/-! Initial pools of the closed, annotated source terms. Only the logical
thread annotations are forgotten. The machine still supports observations. -/

@[expose] public section
namespace SSA.CASChoice

open Nom RAV
open Atomic.Counting (IFam)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

abbrev Pool (X : Type) [Nominal A X] := St A (Atomic.gsigW A (IFam A)) X

noncomputable abbrev casPool : Pool A Bit := St.init (Tree.forget ((flipCas (A := A)).den .unit))
noncomputable abbrev flipPool : Pool A Bit := St.init (Tree.forget ((primitive (tested A)).den .unit))

noncomputable abbrev numberPool : Pool A (Val A) := St.init (Tree.forget ((number (A := A)).den .unit))
noncomputable abbrev pickPool : Pool A (Val A) := St.init (Tree.forget ((pick (A := A)).den .unit))

variable {A} {X : Type} [Nominal A X]

/-- All three failure modes of the original scheduler are excluded. -/
def Total (σ : Pool A X) (V : RA.View A) (m : Mem A) : Prop :=
  let c := (σ, Views.init V)
  ¬ RPoolFaults (machine A) c m ∧ ¬ RPoolDeadlocks9BA (machine A) c m ∧
    ¬ RPoolDiverges (machine A) c m

/-- The two return observations at the input memory, in the model's
own quotient by restriction of fresh names. -/
noncomputable def choices (f : Bit → X) (m : Mem A) : Option (Set (Option (Res A (X × Mem A)))) :=
  some {o | ∃ b, o = some (Res.mk ∅ (f b, m))}

end SSA.CASChoice
