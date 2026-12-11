module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Defs

namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Proofs
open Core Arithmetic
open HOL4.FromLem.Word (ops families)
variable {O : HOL4.TypeOps} {B : Scalars O} {H : HOL4.Families O} (A : Carriers B H)
  {S : HOL4.Signature (ops O)} (m : Meaning H) {a b : Ty 0} {s : Shape a} {t : Shape b}

private theorem app (f : V (a.arr b)) (x : V a) :
    (s.arr t).encode A f (s.encode A x) = t.encode A (f x) := by
  change t.encode A (f ((s.encode A).symm (s.encode A x))) = _
  rw [Equiv.symm_apply_apply]

private theorem eq (k : Kind) (s : Shape k.ty) :
    (HOL4.FromLem.Basic.eqT (s.ty B)).closed ((kernel m).restrict S) =
      (s.arr (s.arr .bool)).encode A (eval (equal k)) := by
  funext u v
  obtain ⟨x, rfl⟩ := (s.encode A).surjective u
  obtain ⟨y, rfl⟩ := (s.encode A).surjective v
  erw [app, app, equal_eq]
  apply Bool.eq_iff_iff.mpr
  exact (HOL4.FromLem.Basic.eqT_true _ _ _ _ _).trans
    ((s.encode A).injective.eq_iff.trans (@decide_eq_true_iff (x = y) ((inferInstance : DecidableEq k.carrier) x y)).symm)

public theorem value {u : Closed F a} (c : Code u s) (i : Imports B S c.inputs)
    (ok : ∀ r h, (i r h).Law A m) :
    (c.lower i).closed ((kernel m).restrict S) = s.encode A (eval u) := by
  induction c with
  | eq k d => exact eq A m k d
  | input r d => exact ok ⟨r,d⟩ (List.mem_singleton_self _)
  | app f x hf hx =>
    let l : Imports B S f.inputs := fun r h => i r (List.mem_append_left _ h)
    let r : Imports B S x.inputs := fun r h => i r (List.mem_append_right _ h)
    let M := (kernel m).restrict S
    change (f.lower l).closed M ((x.lower r).closed M) = _
    erw [hf l (fun _ _ => ok _ _), hx r (fun _ _ => ok _ _), app]; rfl

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Cartesian.Proofs
