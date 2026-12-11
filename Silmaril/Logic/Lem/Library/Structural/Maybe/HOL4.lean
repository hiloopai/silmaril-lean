module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Thms

/-! # Agreement of the parsed eliminator with the HOL4 option theory -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural.Maybe
open Core Shallow

namespace Target
open HOL4.FromLem.Datatype.Maybe (pattern)

theorem profile : HOL4.FromLem.Datatype.Maybe.group = Maybe.group [] :=
  Structural.Source.shape_injective (by lem_rfl)

variable {T : TypeModel} (g : HOL4.FromLem.Datatype.Maybe.group.Realizes T)
  (δ : TyEnv 1)

def view := Maybe.view (profile ▸ g) δ

theorem pattern_eq (R : Type) (d : R) (f : (δ 0).carrier → R) (x : Value T δ) :
    pattern g δ R d f x = (view g δ x).elim d f := by
  change (if Structural.Source.test g profile Fin.elim0 δ 0 (1 : Fin 2) x
    then f (Structural.Source.project g profile Fin.elim0 δ 0 (1 : Fin 2) x (0 : Fin 1)) else d) = _
  erw [Structural.Source.test_eq, Structural.Source.project_eq]
  change _ = (unpack (profile ▸ g) δ x).elim d f; unfold unpack; split <;> rfl

variable {D : TypeModel} (h : (group Structural.Source.old).Realizes D) (B : HOL.Pointed)

/-- Run the source eliminator on the re-encoded HOL4 scrutinee. -/
def mapped (d : B.carrier) (f : (δ 0).carrier → B.carrier) (x : Value T δ) : B.carrier :=
  let ρ := (#v[δ 0, B] : Vector HOL.Pointed 2).get
  (Source.casesRef h).apply ρ d f (Source.rep h (k := 1) ρ (view g δ x))

theorem agrees : pattern g δ B.carrier = mapped g δ h B := by
  funext d f x; erw [pattern_eq]
  exact (Source.cases_rep h (#v[δ 0, B] : Vector HOL.Pointed 2).get d f (view g δ x)).symm

end Target
end Silmaril.Logic.Lem.Library.Structural.Maybe

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

open Lem.Library.Structural.Source (old)
open Lem.Library.Structural.Maybe.Target (mapped)

/-- Both case laws and the standard constructor interpretation are witnessed
by `exists_model`. The source model can be the allocator's own `check.law`. -/
theorem parsed_eliminator {O : TypeOps} {B : Library O} {fresh : O head = none}
    {D T : Lem.Core.TypeModel} (g : group.Realizes T) (h : (Lem.Library.Structural.Maybe.group old).Realizes D)
    (A C : Ty (pin B fresh).ops 0) (X : Model (sig B fresh))
    (std : @Standard _ T (pin B fresh).library X.families)
    (agree : Implements (bindings B fresh) g (X.reduct (inclusion B fresh)) (fun _ => A))
    (hn : (absentLaw B fresh A C).closed X = true) (hj : (presentLaw B fresh A C).closed X = true) :
    HEq ((maybeT B fresh A C).closed X)
      (mapped g (params X.families (fun _ => A)) h ⟨_, @HOL.defaultValue _ X.families.toHOL C.lower⟩) :=
  (case_agrees g A C X std agree hn hj).trans
    (heq_of_eq (Lem.Library.Structural.Maybe.Target.agrees g (params X.families (fun _ => A)) h
      ⟨_, @HOL.defaultValue _ X.families.toHOL C.lower⟩))

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
