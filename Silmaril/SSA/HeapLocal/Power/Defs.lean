module

public import Silmaril.SSA.HeapLocal.Actions.Thms

/-! # The subobject of the separating function space satisfying the algebra law -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal.Algebra

open _root_.SSA HeapSlice
variable {A H : Type} [DecidableEq A] [Infinite A] [NomSepAlg A H] [Store A H] {b : Bool}
  (Y Z : Alg A H b) {U V : Family A H}

/-- Test a section by precomposing with a computation in the argument slot. -/
noncomputable def test (k : Arr b U Y.A) : Hom (wand Y.A Z.A) (wand U Z.A) :=
  curry (pull Z (ctx (wand Y.A Z.A) k) (ev Y.A Z.A))

noncomputable def linearSections : HeapSlice.Predicate (wand Y.A Z.A) where
  holds f := test Y Z (ret b (act Y)) f = test Y Z (Hom.id (T b Y.A)) f
  rename π x h := by rw [Hom.map_smul, Hom.map_smul, h]

/-- Equalizer of interpreting the input before and after evaluation. -/
noncomputable abbrev homBase := (linearSections Y Z).sub

noncomputable def includeHom : Hom (homBase Y Z) (wand Y.A Z.A) :=
  (linearSections Y Z).incl

noncomputable def eval : Hom (tensor (homBase Y Z) Y.A) Z.A :=
  uncurry (includeHom Y Z)

noncomputable def applyHom (f : Hom U (homBase Y Z)) : Hom (tensor U Y.A) Z.A :=
  (tensorMap f (Hom.id Y.A)).comp (eval Y Z)

theorem applyHom_comp (u : Hom V U) (f : Hom U (homBase Y Z)) :
    applyHom Y Z (u.comp f) = (tensorMap u (Hom.id Y.A)).comp (applyHom Y Z f) := rfl

theorem uncurry_include (f : Hom U (homBase Y Z)) :
    uncurry (f.comp (includeHom Y Z)) = applyHom Y Z f := rfl

end Silmaril.SSA.HeapLocal.Algebra
