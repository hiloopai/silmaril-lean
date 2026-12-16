module

public import Silmaril.SSA.IndexedKrishnaswami.Rows
public import Silmaril.Proofs.SSA.IndexedKrishnaswami.Products

/-! One product argument works for pure data, labels and EEC† additive records. -/

@[expose] public section

namespace Silmaril.Proofs.SSA.IndexedKrishnaswami.Products

open SSA.Indexed

variable {α : Type} {P : α → Type} {c : Connective α} (p : Products c P)
  {n m : Nat} {w : Fin m → Nat} (A : Fin n → α) (e : (Σ i, Fin (w i)) ≃ Fin n)

abbrev make := @Connective.pack α c P p.nil p.pair
abbrev take := @Connective.pick α c P p.l p.r

theorem ext (symm : ∀ {a} {v v' : P a}, p.rel v v' → p.rel v' v)
    {v v' : P (c.fold A)} (h : ∀ i, p.rel (p.take A i v) (p.take A i v')) : p.rel v v' :=
  p.trans (symm (p.pack_pick A v)) (p.trans (p.pack_congr A _ _ h) (p.pack_pick A v'))

theorem take_nest (v : P (c.fold A)) (i : Fin m) (j : Fin (w i)) :
    p.rel (p.take (fun k => A (e ⟨i, k⟩)) j (p.take (c.rows A e) i (c.nest p.make p.take A e v)))
      (p.take A (e ⟨i, j⟩) v) :=
  p.trans (p.pick_congr _ j (p.pick_pack _ _ _)) (p.pick_pack _ _ _)

theorem take_flatten (v : P (c.fold (c.rows A e))) (i : Fin m) (j : Fin (w i)) :
    p.rel (p.take A (e ⟨i, j⟩) (c.flatten p.make p.take A e v))
      (p.take (fun k => A (e ⟨i, k⟩)) j (p.take (c.rows A e) i v)) := by
  unfold Connective.flatten
  refine p.trans (p.pick_pack A _ _) ?_
  rw [Equiv.piCongrLeft_apply_apply]
  exact p.refl _

variable (symm : ∀ {a} {v v' : P a}, p.rel v v' → p.rel v' v)
include symm

theorem flatten_nest (v : P (c.fold A)) :
    p.rel (c.flatten p.make p.take A e (c.nest p.make p.take A e v)) v := by
  refine p.ext A symm (fun k => ?_)
  obtain ⟨⟨i, j⟩, rfl⟩ := e.surjective k
  exact p.trans (p.take_flatten A e _ i j) (p.take_nest A e v i j)

theorem nest_flatten (v : P (c.fold (c.rows A e))) :
    p.rel (c.nest p.make p.take A e (c.flatten p.make p.take A e v)) v :=
  p.ext _ symm fun i => p.ext _ symm fun j =>
    p.trans (p.take_nest A e _ i j) (p.take_flatten A e v i j)

end Silmaril.Proofs.SSA.IndexedKrishnaswami.Products
