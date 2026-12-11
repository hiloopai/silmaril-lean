module

public import Silmaril.Logic.Lem.Datatype.Induction.Paramorphism.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Group.Proofs
open Core
variable {H : Header} {G : Group H} {I : TypeModel} (ν : Sizes H.lengths) (δ : TyEnv H.params)
  {R : H.Index → Type} (h : G.Realizes I) (b : G.ParaAlgebra (I := I) ν δ R)

private theorem field {s : Field H} (x : G.Tree (H.values I ν δ) s) :
    x.para ν δ h b = Field.mapChildren ν δ (h.para ν δ b) s (h.fieldEquiv ν δ s x) := by
  induction x with
  | atom => rfl
  | node i c xs _ =>
    exact congrArg (Tree.para ν δ h b) ((h.fieldEquiv ν δ (.member i)).symm_apply_apply _).symm
  | pair _ _ hx hy => exact congrArg₂ Prod.mk hx hy
  | many n xs ih =>
    change List.ofFn _ = List.map _ (List.map _ (List.ofFn xs))
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext ih)

theorem para_make (i : H.Index) (c : G.Tag i) (xs : Curried.Args δ (G.args ν i c)) :
    h.para ν δ b i (h.make ν δ i c xs) =
      b i c xs (fun j => Field.mapChildren ν δ (h.para ν δ b) (G.field i c j) (xs j)) := by
  let ts := fun j => (h.fieldEquiv ν δ (G.field i c j)).symm (xs j)
  change Tree.para ν δ h b ((h.fieldEquiv ν δ (.member i)).symm
    (h.fieldEquiv ν δ (.member i) (.node i c ts))) = _
  rw [Equiv.symm_apply_apply, Tree.para]
  have e (j) : h.fieldEquiv ν δ _ (ts j) = xs j := Equiv.apply_symm_apply ..
  refine congrArg₂ (b i c) (funext e) (funext fun j => ?_)
  rw [field, e]

theorem para_unique (f : (i : H.Index) → Val δ (H.self ν i) → R i)
    (eqn : ∀ i c xs, f i (h.make ν δ i c xs) =
      b i c xs (fun j => Field.mapChildren ν δ f (G.field i c j) (xs j))) :
    f = h.para ν δ b := by
  funext i x
  refine h.inductionOn ν δ (fun i x => f i x = h.para ν δ b i x) ?_ i x
  intro k c xs ih
  rw [eqn, para_make]
  exact congrArg (b k c xs) (funext fun j => Field.mapChildren_congr ν δ _ _ (ih j))

end Silmaril.Logic.Lem.Datatype.Group.Proofs
