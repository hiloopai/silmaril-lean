module

public import Silmaril.Logic.Lem.Recursion.Targets.Native.Thms
public import Silmaril.Logic.HOL4.FromLem.Family.Definition

/-! # A ground definition and an Isabelle judgment for a recursive operator -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Native
open Core HOL4.FromLem
variable {F : Fragment} {n : Nat} {a : Ty n} {D : TypeModel}
  (V : Family.Vocabulary n) (s : Term F Fin.elim0 (.arr a a))

/-- Reuse the existing occurrence compiler and allocator. The new
constant denotes a solution, so its type is the domain of the step. -/
def definition (stem : String) : HOL4.Definition (Family.automatic V s).sig :=
  let d := Family.define V s stem
  { key := d.key, external := d.external, fresh := d.fresh
    scheme := ⟨0, V.ground a, fun i => i.elim0⟩, rhs := hol4Select (Family.body V s) }

/-- A translated sequent over the operator's own finite frame. -/
noncomputable def judgment := Isabelle.HOL.translate
  (equation (ToHOL.represents_term s) (ToHOL.fits s) (select (ToHOL.checked s)))

variable {s} {M : Model F} {δ : TyEnv n} {v : Val δ a} (ok : Determines s M δ v)

include ok in
theorem meaning (stem : String) :
    HEq ((definition V s stem).meaning (Family.parent V s M δ) Fin.elim0) v :=
  ((hol4Select (Family.body V s)).closed_subst_ground _ Fin.elim0).trans
    (hol4_witness ok _ (V.val δ a) (Family.body_agrees V s M δ))

include ok in
/-- Exact on every extension of this parent, including the canonical
one. Conservativity is given by `HOL4.Definition.conservative`. -/
theorem defined_iff (stem : String) :
    let d := definition V s stem
    ∀ X : HOL4.Model d.target, X.reduct d.inclusion = Family.parent V s M δ →
      ((d.equation Fin.elim0).closed X = true ↔ HEq ((d.ref Fin.elim0).closed X) v) := by
  intro d X red
  have val := (congrArg (fun Y => HEq (d.meaning Y Fin.elim0) v) red).mpr (meaning V ok stem)
  exact (d.equation_iff X _).trans ⟨fun h => (heq_of_eq h).trans val, fun h => eq_of_heq (h.trans val.symm)⟩

include ok in
theorem expanded (stem : String) :
    let d := definition V s stem
    HEq ((d.ref Fin.elim0).closed (d.expand (Family.parent V s M δ))) v :=
  let d := definition V s stem
  (defined_iff V ok stem _ (d.reduct_expand _)).mp (d.expand_models _ _)

include ok in
theorem valid :
    Isabelle.Pure.Valid (Isabelle.HOL.expand ((ToHOL.binding s).model M δ)) (judgment s) :=
  isabelle_select (ToHOL.represents_term s) (ToHOL.fits s)
    (Isabelle.HOL.model _) ((ToHOL.binding s).representation M δ) ok

end Silmaril.Logic.Lem.Recursion.Native
