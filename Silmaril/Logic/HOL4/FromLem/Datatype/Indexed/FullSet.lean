module

public import Silmaril.Logic.HOL4.FromLem.Thms
public import Silmaril.Logic.HOL4.Notation
public import Silmaril.Logic.Lem.Datatype.Source.FullSet.Thms

@[expose] public section

/-! # Ruling out an injective constructor in a sorted HOL4 model -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.FullSet

variable {O : TypeOps} (A R : Ty O 0)

def injective : Term (.empty O) [.arr A R] .bool :=
  hol4%[node ⊢ ∀ x y, (node x = node y) → (x = y)]

/-- The negative proposition needs no declaration of the rejected constructor. -/
def sentence : Sentence (.empty O) :=
  .all (.arr A R) (.eq (injective A R) (.bool false))

private theorem injective_iff (M : Model (.empty O)) (ρ : Env M.families [.arr A R]) :
    (injective A R).denote M ρ = true ↔
      Function.Injective ((Term.var .here : Term (.empty O) [.arr A R] _).denote M ρ) := by
  apply (Term.denote_all_iff ..).trans; refine forall_congr' fun x => ?_
  apply (Term.denote_all_iff ..).trans; refine forall_congr' fun y => ?_
  exact (Term.denote_implies_iff ..).trans (imp_congr (Term.denote_eq_iff ..) (Term.denote_eq_iff ..))

theorem sat_iff (K : KernelModel O) :
    (kernelRoom O).Sat (.mk K) (sentence A R).lower ↔
      ∀ node : Value K.families A → Value K.families R, ¬Function.Injective node := by
  rw [sat_lower]
  apply (Term.denote_all_iff ..).trans; refine forall_congr' fun node => ?_
  exact (Term.denote_eq_iff ..).trans (Bool.eq_false_iff.trans (not_congr (injective_iff ..)))

open Lem
variable {D : Core.TypeModel} {B : Library O} (K : KernelModel O) (std : Standard B K.families)
  {n} (σ : Fin n → Ty O 0) (field self : Core.Ty n)

include std in
/-- Transport the shared source diagnostic under the full-set interpretation. -/
theorem rejected (full : Sugar.Sets.Realizes D)
    (found : (Lem.Datatype.Source.FullSet.label? self field).isSome) :
    (kernelRoom O).Sat (.mk K) (sentence ((ty B field).subst σ) ((ty B self).subst σ)).lower := by
  rw [sat_iff, value_ty std, value_ty std]
  exact Lem.Datatype.Source.FullSet.rejected full _ found

include std in
/-- HOL4 expands the set abbreviation to an arrow into Bool. -/
theorem predicate (a : Core.Ty n) :
    (kernelRoom O).Sat (.mk K)
      (sentence ((ty B (.arr (.prod a self) .bool)).subst σ) ((ty B self).subst σ)).lower := by
  rw [sat_iff, value_ty std, value_ty std]
  let _ : Nonempty (Core.Val (params K.families σ) a) := ⟨(a.denote _).point⟩
  exact Lem.Datatype.Source.FullSet.noPredicateNode

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.FullSet
