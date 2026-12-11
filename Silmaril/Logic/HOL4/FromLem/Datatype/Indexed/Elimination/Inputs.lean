module

public import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Quantified.Thms

/-! # Reading a polymorphic definition from a solved HOL4 history -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed

open Lem
open Lem.Standard.VerifiedTargets (includeImports residual restore)
open Lem.Standard.VerifiedTargets.Emitted.Quantified (Same eval_eq)
open Development.Target (hol4)

variable {w z : Elaboration.World} (e : Elaboration.Extension w z) {D : Core.TypeModel}
  (M N : @Core.Model D z.frag) {s : Core.Scheme} (c : z.frag.Const s) (δ : Core.TyEnv s.arity)

/-- Compare only instances in the fully expanded definition, retaining
the entire type assignment, including phantom parameters. -/
def Inputs : Prop :=
  letI := D
  Same (M.reduct (includeImports e)) (N.reduct (includeImports e)) δ
    (residual e (Indreln.Binders.global (Γ := Fin.elim0) c))

variable (V : Family.Supply)

private theorem reconstructed (hs : (hol4 V).Solves e ⟨D, M⟩) :
    (restore e ((Core.Interpretation.mk D M).reduct (includeImports e))).terms = M :=
  eq_of_heq (Core.Interpretation.mk.inj (((hol4 V).solves_iff e ⟨D, M⟩).mp hs)).2

/-- Any two solutions over fixed carriers agree here. This does not
require agreement on other instances or the entire primitive table. -/
theorem Inputs.value (hm : (hol4 V).Solves e ⟨D, M⟩) (hn : (hol4 V).Solves e ⟨D, N⟩)
    (same : Inputs e M N c δ) : M s c δ = N s c δ := by
  let _ := D
  rw [← reconstructed e M V hm, ← reconstructed e N V hn]
  exact eval_eq _ _ δ _ same _

/-- The designated runtime solves the same equations. Only the
primitive occurrences in this symbol at this assignment are pinned. -/
theorem Inputs.runtime {ss} (d : Lem.Standard.Linked .hol ss)
    {X : @Core.Model d.development.world.types d.development.world.frag}
    (ok : (hol4 V).Solves d.development.files.extension ⟨_, X⟩)
    (z : d.development.world.frag.Const s) (θ : Core.TyEnv s.arity)
    (same : Inputs d.development.files.extension X d.development.world.runtime z θ) :
    X s z θ = d.development.world.runtime s z θ :=
  Inputs.value _ _ _ _ _ V ok (Development.Target.compileHOL4_correct d.development V).1 same

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed
