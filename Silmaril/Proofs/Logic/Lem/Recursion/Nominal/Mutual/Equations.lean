module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Defs

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
open Core Datatype
variable {a : Family} {s : Field a.H} {I : TypeModel} (δ : TyEnv 0) (f : a.Table (I := I) δ)

theorem mapped (r : Read a s) (x : Val δ (s.type Fin.elim0)) :
    r.folded δ (Field.mapChildren Fin.elim0 δ f s x) = r.value δ Collect.standard f x := by
  funext vs
  cases r with
  | direct => rfl
  | each | snd | keep => exact List.map_map

variable {F : Fragment} (b : Code F a) (M : @Model I F) (h : a.G.Realizes I)

private theorem at_node (i : a.Id) (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c) :
    b.algebra δ M i c xs (fun j => Field.mapChildren Fin.elim0 δ f (a.G.field i c j) (xs j)) =
      fun vs => (b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) := by
  funext vs
  exact congrArg ((b i c).eval δ M xs vs) (funext fun j => funext fun r => mapped δ f r (xs j))

theorem equations : b.Equations δ M h Collect.standard (b.run δ M h) := by
  intro i c xs vs
  exact congrFun ((h.para_make Fin.elim0 δ (b.algebra δ M) i c xs).trans
    (at_node δ (b.run δ M h) b M i c xs)) vs

theorem unique (eq : b.Equations δ M h Collect.standard f) : f = b.run δ M h := by
  apply h.para_unique Fin.elim0 δ (b.algebra δ M) f
  intro i c xs
  exact (funext (eq i c xs)).trans (at_node δ f b M i c xs).symm

theorem local_on (g : a.Table (I := I) δ) (i : a.Id) (c : a.G.Tag i) (xs : Inputs (I := I) δ a i c)
    (eq : ∀ k y, Child h Fin.elim0 δ ⟨k, y⟩ ⟨i, h.make Fin.elim0 δ i c xs⟩ → f k y = g k y)
    (vs : a.Args (I := I) δ) :
    (b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) =
      (b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard g (xs j)) := by
  refine congrArg ((b i c).eval δ M xs vs) (funext fun j => funext fun r => ?_)
  suffices ∀ {s} (r : Read a s) (x : Val δ (s.type Fin.elim0)),
      (∀ k y, Occurs (H := a.H) (I := I) Fin.elim0 δ ⟨k, y⟩ s x → f k y = g k y) →
      r.value δ Collect.standard f x = r.value δ Collect.standard g x from
    this r (xs j) fun k y hk => eq k y ((child_make h Fin.elim0 δ _ _ c xs).2 ⟨j, hk⟩)
  intro s r x same
  funext ps
  cases r with
  | direct k => exact congrFun (same k x rfl) ps
  | each k =>
    exact List.map_congr_left fun y hy =>
      congrFun (same k y (Traversal.member (H := a.H) (I := I) Fin.elim0 δ k x hy)) ps
  | snd tag k =>
    exact List.map_congr_left fun y hy =>
      congrFun (same k y.2 (Traversal.member_snd (H := a.H) (I := I) Fin.elim0 δ (.atom tag) k x hy)) ps
  | keep tag k =>
    exact List.map_congr_left fun y hy => congrArg (Prod.mk y.1)
      (congrFun (same k y.2 (Traversal.member_snd (H := a.H) (I := I) Fin.elim0 δ (.atom tag) k x hy)) ps)

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Proofs
