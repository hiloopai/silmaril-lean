module

public import Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Defs

namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Proofs

open Datatype Core
variable {H : Header} {G : Group H} {V : H.Atom → Type}
  {D : TypeModel} (h : G.Realizes D) {ν : Sizes H.lengths} {δ : TyEnv H.params}
  (e : ∀ a, H.values D ν δ a ≃ V a)

public theorem coordinates_field {s : Field H} (x : G.Tree (H.values D ν δ) s) :
    coordinates h e s (h.fieldEquiv ν δ s x) = unpack G V s (x.map (fun a => e a)) := by
  induction x with
  | atom => rfl
  | node i c xs _ =>
    exact congrArg (relabel e (.member i)) ((h.fieldEquiv ν δ (.member i)).symm_apply_apply _)
  | pair x y hx hy => exact congrArg₂ Prod.mk hx hy
  | many n xs ih =>
    change List.map _ (List.map _ (List.ofFn xs)) = List.map _ (List.ofFn _)
    rw [List.map_ofFn, List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext ih)

public theorem make (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (G.args ν i c)) :
    coordinates h e (.member i) (h.make ν δ i c xs) = ctor G V i c (args h e i c xs) := by
  let ts := fun j => (h.fieldEquiv ν δ (G.field i c j)).symm (xs j)
  change coordinates h e (.member i) (h.fieldEquiv ν δ (.member i) (.node i c ts)) = _
  rw [coordinates_field]
  refine congrArg (Group.Tree.node i c) (funext fun j => ?_)
  change (ts j).map (fun a => e a) = (unpack G V _).symm (coordinates h e _ (xs j))
  apply (unpack G V (G.field i c j)).injective
  rw [Equiv.apply_symm_apply, ← coordinates_field]
  exact congrArg (coordinates h e _) ((h.fieldEquiv ν δ _).apply_symm_apply (xs j))

public theorem fold_map {R : H.Index → Type} (b : G.Algebra V R)
    {s : Field H} (x : G.Tree (H.values D ν δ) s) :
    (x.map (fun a => e a)).fold b = results e s (x.fold (branches e b)) := by
  induction x with
  | atom => rfl
  | node i c xs ih => exact congrArg (b i c) (funext ih)
  | pair x y hx hy => exact congrArg₂ Prod.mk hx hy
  | many n xs ih =>
    change List.ofFn _ = List.map _ (List.ofFn _)
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext ih)

public theorem curry_uncurry {n k : Nat} (θ : TyEnv n) (a : Fin k → Ty n) (r : Ty n)
    (f : @Val _ D θ (Ty.arrows a r)) : Curried.curry θ a r (Curried.uncurry θ a r f) = f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext x
    exact ih (fun j => a j.succ) (f x)

end Silmaril.Logic.Lem.ToIsabelle.Variant.Regular.Proofs
