module

public import Silmaril.SSA.MorphismCompleteness.RigidLabels

/-!
# Pure payload orbits

A new observation of the back edge in Neel Krishnaswami's assertion
calculus. See `NOTICES/KrishnaswamiSSA` for the pinned source.
-/

@[expose] public section

namespace Silmaril.SSA.MorphismCompleteness.Grades

open _root_.SSA Ref

/-- All arguments visited by the silent loop `update f v`, including
the initial payload. The environment is kept fixed. -/
def orbit {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} (I : Model N S W) {Γ : Ctx S} {A : S.Ty}
    (f : Tm S .pure (A :: Γ) A) (v : Tm S .pure Γ A) (γ : I.env Γ) : Set (I.ty A) :=
  Set.range fun n => (fun a => I.val f (γ, a))^[n] (I.val v γ)

end Silmaril.SSA.MorphismCompleteness.Grades
