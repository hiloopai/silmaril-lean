module

public import Silmaril.Logic.Lem.Numeric.Shallow.Matrix
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Independent

/-! # An implementation of the parsed matrix family without imported operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Matrix
open Core (Term TyEnv TypeModel)
open Vector.Church (elem code pure noGlobals encode get getGather)
variable (ν : Assignment 4) (ok : Satisfies sc.ranges ν)

/-- Extract the half-open row with the original nonlinear range certificates. -/
def rowIndex : Fin (ν 0) → Fin (ν 0 * ν 1) :=
  Pattern.sliceIndex (ν 0 * ν 2) (ν 0) ((end_eq ν ok).le.trans (fits ν ok))

/-- A single closed term for each admitted assignment. All slicing and
indexing is implemented inside the term. -/
def rowCode : Term pure Fin.elim0 (.arr (code elem (ν 0 * ν 1)) elem) :=
  getGather elem _ (rowIndex ν ok) ⟨ν 3, column ν ok⟩

variable (U : TypeModel) (δ : TyEnv 1)

theorem eval_rowCode :
    letI := U
    (rowCode ν ok).value (noGlobals U) δ =
      (get elem _ ⟨ν 0 * ν 2 + ν 3, in_bounds ν ok⟩).value (noGlobals U) δ :=
  Vector.Church.getGather_eq (T := U) (a := elem) (Γ := Fin.elim0) δ (fun i => i.elim0)
    (rowIndex ν ok) ⟨ν 3, column ν ok⟩

variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

theorem eval_cell (xs : Fin (ν 0 * ν 1) → (δ 0).carrier) :
    letI := U
    (rowCode ν ok).value (noGlobals U) δ (encode (T := U) elem _ δ xs) =
      (cell ht).atModel (carriers ht) ν ok δ xs := by
  let _ := U
  rw [eval_rowCode, value ht]
  exact Vector.Church.eval_get (T := U) (a := elem) (Γ := Fin.elim0) δ (fun i => i.elim0) xs _

/-- Ground definitions for all assignments. The printed stem does not
identify an instance across the separate layouts. -/
noncomputable def hol4Code (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    sc.Values (Vector.types (linked ht).prepared.types) :=
  letI := U
  fun ν ok δ xs => HOL4.FromLem.Family.read v (rowCode ν ok) stem (noGlobals U) δ (encode (T := U) elem _ δ xs)

noncomputable def isabelleCode : sc.Values (Vector.types (linked ht).prepared.types) :=
  fun ν ok δ xs => Vector.Church.readIsabelle U (rowCode ν ok) δ (encode (T := U) elem _ δ xs)

theorem hol4Code_eq (v : HOL4.FromLem.Family.Vocabulary 1) (stem : String) :
    hol4Code U ht v stem = (cell ht).atModel (carriers ht) := by
  funext ν ok δ xs
  rw [hol4Code, HOL4.FromLem.Family.read_eq]
  exact eval_cell ν ok U δ ht xs

theorem isabelleCode_eq : isabelleCode U ht = (cell ht).atModel (carriers ht) := by
  funext ν ok δ xs
  rw [isabelleCode, Vector.Church.readIsabelle_eq]
  exact eval_cell ν ok U δ ht xs

/-- An independently interpreted HOL4 signature, at every expressible
element type. The nominal vector head need not have the source meaning. -/
theorem hol4At_cell {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}
    (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ U B N.families) (σ : Fin 1 → HOL4.Ty O 0) :
    let δ := HOL4.FromLem.params N.families σ
    ∀ xs, Vector.Church.hol4At N std σ (rowCode ν ok) (encode (T := U) elem _ δ xs) =
      (cell ht).atModel (carriers ht) ν ok δ xs := by
  intro δ xs
  rw [Vector.Church.hol4At_eq]
  exact eval_cell ν ok U δ ht xs

/-- An independently interpreted reduct of the Isabelle frame. -/
theorem isabelleAt_cell.{u} (N : HOLLight.Model.{u} (ToIsabelle.frame (rowCode ν ok)).sig.sig)
    (A : Lem.ToHOL.AtomEquiv U (ToIsabelle.frame (rowCode ν ok)).layout δ N)
    (ρ : HOLLight.TypeValuation.{u}) (η : HOLLight.FreeEnv N ρ) (xs : Fin (ν 0 * ν 1) → (δ 0).carrier) :
    Vector.Church.isabelleAt (rowCode ν ok) δ N A ρ η (encode (T := U) elem _ δ xs) =
      (cell ht).atModel (carriers ht) ν ok δ xs := by
  rw [Vector.Church.isabelleAt_eq]
  exact eval_cell ν ok U δ ht xs

end Silmaril.Logic.Lem.Numeric.Matrix
