module

public import Silmaril.SSA.HeapLocal.Algebra.Thms
public import Silmaril.SSA.HigherEEC.ResourceThms

/-!
# Structural EEC† parameters in Neel Krishnaswami's separation model

New comparison for *A commutative state monad over heaps*,
`notes/heap-monad.md` §6. HigherEEC supplies the Set-indexed
products, coproducts and model. Here the parameter is the free
algebra on a discrete family at the empty footprint.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice CategoryTheory Limits HigherEEC.Structural
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  {B : Type} {P Q R : Alg A H b}

noncomputable abbrev values (A H : Type) [DecidableEq A] [Infinite A] [NomSepAlg A H]
    [Store A H] (b : Bool) (B : Type) : Alg A H b := Free b (discrete B)

noncomputable abbrev copiesOf (B : Type) (P : Alg A H b) := ∐ fun _ : B => P

noncomputable abbrev powerOf (B : Type) (P : Alg A H b) := ∏ᶜ fun _ : B => P

def discreteUnit (B : Type) : bundle (HeapSlice.unit A H) B ≅ discrete B :=
  (bundleIso B _).symm ≪≫ (laws A H).rightUnitor _

/-- Free discrete values are the copower of the separating unit. -/
noncomputable def valuesIso (B : Type) : copiesOf B (one A H b) ≅ values A H b B :=
  freeCopies (HeapSlice.unit A H) (monadOver A H b) B ≪≫ (free A H b).mapIso (discreteUnit B)

noncomputable def literal (i : B) : one A H b ⟶ values A H b B :=
  (free A H b).map (slot (HeapSlice.unit A H) i ≫ (discreteUnit B).hom)

noncomputable def inject (P : Alg A H b) (i : B) : P ⟶ tensorAlg (values A H b B) P :=
  (leftUnit P).inv ≫ both (literal i) (𝟙 P)

noncomputable def copowerIso (B : Type) (P : Alg A H b) :
    copiesOf B P ≅ tensorAlg (values A H b B) P :=
  letI := (tensorAdjunction P).leftAdjoint_preservesColimits.{0,0}
  Sigma.mapIso (fun _ : B => (leftUnit P).symm) ≪≫
    (PreservesCoproduct.iso (tensorWith P) (fun _ : B => one A H b)).symm ≪≫
    (tensorWith P).mapIso (valuesIso B)

end Silmaril.SSA.HeapLocal.Algebra
