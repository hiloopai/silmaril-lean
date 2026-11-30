module

public import Mathlib.CategoryTheory.Category.Preorder
public import Silmaril.Semantics.Categories.Duoidal.Thms
public import Silmaril.Semantics.Categories.Duoidal.Examples.Brookes.Carrier.Thms

/-! # The thin duoidal category of closed Brookes commands -/

@[expose] public section

namespace Silmaril.Semantics.Categories.Duoidal.Examples.Brookes

open CategoryTheory Silmaril.Semantics.Brookes

universe u

/-- A monotone command product with associativity and skip unit laws induces a monoidal
structure on the inclusion category. -/
@[instance_reducible] def monoidalWithSkip {Store : Type u}
    (tensor : Command Store → Command Store → Command Store)
    (mono : ∀ {a a' b b'}, a ≤ a' → b ≤ b' → tensor a b ≤ tensor a' b')
    (assoc : ∀ a b c, tensor (tensor a b) c = tensor a (tensor b c))
    (leftUnit : ∀ a, tensor Command.skip a = a)
    (rightUnit : ∀ a, tensor a Command.skip = a) : MonoidalCategory (Command Store) where
  tensorObj := tensor
  whiskerLeft _ _ _ f := homOfLE (mono le_rfl (leOfHom f))
  whiskerRight f _ := homOfLE (mono (leOfHom f) le_rfl)
  tensorUnit := Command.skip
  associator a b c := eqToIso (assoc a b c)
  leftUnitor a := eqToIso (leftUnit a)
  rightUnitor a := eqToIso (rightUnit a)
  tensorHom_def _ _ := rfl
  id_tensorHom_id _ _ := Subsingleton.elim _ _
  tensorHom_comp_tensorHom _ _ _ _ := Subsingleton.elim _ _
  whiskerLeft_id _ _ := Subsingleton.elim _ _
  id_whiskerRight _ _ := Subsingleton.elim _ _
  associator_naturality _ _ _ := Subsingleton.elim _ _
  leftUnitor_naturality _ := Subsingleton.elim _ _
  rightUnitor_naturality _ := Subsingleton.elim _ _
  pentagon _ _ _ _ := Subsingleton.elim _ _
  triangle _ _ := Subsingleton.elim _ _

/-- Closed concatenation, with skip as unit. -/
@[instance_reducible] def sequential (Store : Type u) : MonoidalCategory (Command Store) :=
  monoidalWithSkip Command.seq (fun ha hb => seq_mono ha hb)
    Command.seq_assoc Command.skip_seq Command.seq_skip

/-- Closed shuffle, with skip as unit. -/
@[instance_reducible] def parallel (Store : Type u) : MonoidalCategory (Command Store) :=
  monoidalWithSkip Command.parallel (fun ha hb => parallel_mono ha hb)
    parallel_assoc Command.skip_parallel Command.parallel_skip

/-- The staged-to-independent comparison and the three maps supplied by the common unit. -/
def duoidal (Store : Type u) : Structure (sequential Store) (parallel Store) :=
  Structure.ofThin (sequential Store) (parallel Store)
    (fun a b c d => homOfLE (exchange a b c d))
    ((sequential Store).leftUnitor Command.skip).hom
    ((parallel Store).leftUnitor Command.skip).inv
    (𝟙 Command.skip)

end Silmaril.Semantics.Categories.Duoidal.Examples.Brookes
