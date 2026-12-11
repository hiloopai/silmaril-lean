module

public import Silmaril.Logic.Lem.Numeric.Shallow.Targets
public import Silmaril.Logic.Lem.Numeric.Vector.Church.Targets

/-! # Compiling constrained families with vector meanings obtained from target syntax -/

public section
namespace Silmaril.Logic.Lem.Numeric
open Core (Fragment Hom Model TypeModel)
open HOL4.FromLem.Family (Vocabulary)
variable {T : TypeModel} (U : TypeModel) {F : Fragment} {M : @Model (Vector.types T) F}
  (D : @Pattern.Includes (Vector.types T) _ _ M (@Core.Data.model (Vector.types T)))
  {n k : Nat} (s : Scheme n k) (e : s.Body (F.sum Vector.fragment))

/-- Vector slots are supplied by fresh translated HOL4 definitions.
Only the data inclusion is required of the arbitrary parent. -/
theorem Scheme.hol4_realized (v : ∀ i, Vocabulary i) (stem : String) :
    letI := Vector.types T
    s.hol4Values (v n) stem (s.definitions (D.hom.comp Hom.left) Hom.right e)
      (M.sum (Vector.Church.hol4Model T U v)) = s.denote (M.sum (Vector.model T)) e := by
  let _ := Vector.types T
  rw [Vector.Church.hol4Model_eq]
  exact s.hol4_compile (M := M.sum (Vector.model T)) ⟨D.hom.comp Hom.left, D.agrees⟩ ⟨Hom.right, rfl⟩ e (v n) stem

/-- The extension of the Isabelle table interprets the entire family,
using decoded checked terms for the bit and vector slots. -/
theorem Scheme.isabelle_realized :
    letI := Vector.types T
    s.isabelleValues (s.definitions (D.hom.comp Hom.left) Hom.right e)
      (M.sum (Vector.Church.isabelleModel T U)) = s.denote (M.sum (Vector.model T)) e := by
  let _ := Vector.types T
  rw [Vector.Church.isabelleModel_eq]
  exact s.isabelle_compile (M := M.sum (Vector.model T)) ⟨D.hom.comp Hom.left, D.agrees⟩ ⟨Hom.right, rfl⟩ e

/-- For a checked specialization of a parent symbol, compile with either
realization or specialize its native function. The equality ranges over
the entire caller domain. The match supplies the callee range proof. -/
theorem Adapter.Match.targets_realized {f : Family F} {cs : List (Constraint k)}
    {obs : Adapter.Observations f.arity f.lengths n k} (u : Adapter.Match f.scheme cs obs)
    (v : ∀ i, Vocabulary i) (stem : String) :
    letI := Vector.types T
    let g := f.map (Hom.left (G := Vector.fragment))
    let s := Scheme.mk cs (f.scheme.body.subst u.types u.sizes)
    let ds := s.definitions (D.hom.comp Hom.left) Hom.right (g.global u.types u.sizes u.admitted).expr
    let value := Scheme.Values.pull (f.denote M) u.types u.sizes u.admitted
    s.hol4Values (v n) stem ds (M.sum (Vector.Church.hol4Model T U v)) = value ∧
      s.isabelleValues ds (M.sum (Vector.Church.isabelleModel T U)) = value := by
  dsimp only
  erw [Scheme.hol4_realized U D, Scheme.isabelle_realized U D, (f.map Hom.left).denote_pull]
  exact ⟨rfl, rfl⟩

end Silmaril.Logic.Lem.Numeric
