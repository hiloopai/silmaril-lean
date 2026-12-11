module

public import Silmaril.Logic.Lem.Recursion.Spine.BitReader.Defs
import all Silmaril.Logic.Lem.Library.Word.Bodies.Context
import all Silmaril.Logic.Lem.Shallow.Notation

public section
namespace Silmaril.Logic.Lem.Recursion.Spine.BitReader.Proofs
open Core Library Word.Bodies
open scoped Shallow
set_option maxRecDepth 60000

variable {base} (s : Word.Representation.Shapes (Scalar.types base)) (t : Surface.Target)

private def equation (xs : List Bool) : Prop :=
  let v := integerSite s t
  letI := Scalar.types base
  let q := program s t
  let δ : TyEnv q.1.sig.params.length := fun _ => ⟨Bool, false⟩
  let ys := (show List Bool = List (Val δ q.1.elt) by lem_rfl) ▸ xs
  let f := (q.2.body v.world.data v.world.lists).value v.runtime δ
  q.1.pos.At ys f (q.1.value v.runtime δ f ys)

private theorem solves (xs : List Bool) : equation s t xs := by
  let _ := Scalar.types base
  let q := program s t
  let v := integerSite s t
  have on : v.world.rules.isSome := by simp [v.enabled]
  have e := (q.1.valid_iff _).mp (q.2.valid v.runtime)
  erw [← q.2.body_eq v.world.data v.world.lists v.runtime (v.world.dataLaw on) (v.world.listsLaw on)] at e
  exact e _ _

private theorem step_eq (xs : List Bool) :
    equation s t xs = (∀ i, read s t i xs = Word.Bodies.step s t (read s t) i xs) := by
  cases xs with
  | nil => lem_rfl
  | cons b bs => cases b <;> lem_rfl

theorem fixed : Word.Bodies.step s t (read s t) = read s t :=
  funext fun i => funext fun xs => (((step_eq s t xs) ▸ solves s t xs) i).symm

end Silmaril.Logic.Lem.Recursion.Spine.BitReader.Proofs
