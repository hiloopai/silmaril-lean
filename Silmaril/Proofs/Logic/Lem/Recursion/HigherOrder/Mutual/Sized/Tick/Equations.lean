module

public import Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Tables
import all Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.String.Defs

namespace Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Proofs
open Core
open scoped Shallow

variable {U : TypeModel} (v : header.Index) (δ : TyEnv 1)

private theorem both (f g : Rows (U := U) v δ)
    (l : env f 0 = env g 0) (r : env f 1 = env g 1) : f = g :=
  have e : ∀ i, env f i = env g i := Fin.forall_fin_two.mpr ⟨l, r⟩
  funext fun x => congrFun (e x.1) x.2

public theorem generic (loop : Bool) (f : Rows (U := U) v δ) :
    step (bodies loop v) (@Elaboration.World.model previous U) δ f = next loop v δ f := by
  apply both <;> cases loop <;> lem_rfl

public theorem runtime (V : Hom Numeric.Vector.fragment previous.frag) (loop : Bool) (f : Rows (U := previous.types) v δ) :
    letI := previous.types
    step ((origin loop).bodies V v) previous.runtime δ f = next loop v δ f := by
  apply both <;> cases loop <;> lem_rfl

public theorem unique (f : Rows (U := U) v δ) : next false v δ f = f ↔ f = answer v δ := by
  constructor
  · intro h
    have two : next false v δ (next false v δ f) = answer v δ := by apply both <;> rfl
    simpa only [h] using two
  · rintro rfl; apply both <;> rfl

public theorem loops (c : Bool) : next true v δ (cyclic (U := U) v δ c) = cyclic v δ c := by
  apply both <;> funext a b flag <;> change Bool at flag <;> cases flag <;> rfl

public theorem distinct : cyclic (U := U) v δ false ≠ cyclic (U := U) v δ true := by
  intro h
  let x := (δ 0).point
  let xs := ((Numeric.Ty.vector .bool (.var 0) : Numeric.Ty 1 1).erase v.val).denote δ |>.point
  let test (f : Rows (U := U) v δ) := env f 0 (fun _ => true, false) (fun _ => true, false) false x xs
  exact Bool.noConfusion (show false = true from congrArg test h)

end Silmaril.Logic.Lem.Recursion.HigherOrder.Mutual.Sized.Tick.Proofs
