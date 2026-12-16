module

public import Silmaril.SSA.Refinement.GradedRunValidity.Thms
public import Silmaril.SSA.Refinement.RunValidity.Examples
public import Silmaril.SSA.KrishnaswamiValidity.Std.Example.Thms

/-! Run contracts for **Neel Krishnaswami**'s standard effect table and
for a label that needs no action laws. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Refinement.GradedRunValidity

open Ref
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

/-- Allocate, fork the writer, join, read and free. The post specifies
result 1 and the empty heap. The effect is the grade in the derivation. -/
theorem program :
    Valid (EffSemD16.std Std.equivariantD16 Std.noInventD16 Heap.w1 Std.localActD16)
      (.reg (𝓔 := Std.Graded.eff A) .part (RunValidity.Examples.exits A) Std.prog19BA
        (obsAD16 (Std.thrD16 A) [] ⊤ ∅) Std.eff19BA) :=
  sound_std Std.equivariantD16 Std.noInventD16 Heap.w1 Std.localActD16 Std.specs_validD16
    (Std.Graded.eff_actValid A) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (Std.Graded.prog1_der (Ax := fun _ _ _ _ => False) .part)

/-- The identity label has the run and effect clauses even with a table
that misgrades flip. This table has no counterpart in the old calculus. -/
theorem stoup_without_bundle (Es : EffSemD16 (Std.modelD16 A))
    {Γ : Ctx Std.sigD16} {ξ : Comp Γ} {l : Std.sigD16.LTy}
    (L : LTyRD16 (Std.thrD16 A).parts Γ l) :
    Valid Es (.lab (𝓔 := Std.Graded.unitActions A) (ξ := ξ) .part L .stoup L) ∧
      ¬ ∃ b : CEffAlg9BA (Std.thrD16 A), b.graded = Std.Graded.unitActions A :=
  ⟨⟨RunValidity.Institution.label_iff.mpr
    (SafeRel.ValidLab.stoup (R := RunValidity.runPart _) RunValidity.ret L), CEffLab9BA.stoup L⟩,
    fun hb => Std.Graded.unitActions_not_actValid A ((Graded.CEffAlg.exists_bundle_iff _).mp hb)⟩

end SSA.Refinement.GradedRunValidity
