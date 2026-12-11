module

public import Silmaril.Logic.Lem.Core.Datatype.Defs

public section

namespace Silmaril.Logic.Lem.Core.Datatype.Proofs

variable {D : Decl} {δ : TyEnv D.params}

theorem inductionOn (P : D.Tree δ → Prop)
    (step : ∀ i p xs, (∀ j, P (xs j)) → P (D.node i p xs)) (t : D.Tree δ) : P t := by
  induction t with
  | mk l xs ih =>
      obtain ⟨i, p⟩ := l
      exact step i p xs ih

theorem base_iff (D : Decl) (δ : TyEnv D.params) :
    D.base?.isSome ↔ Nonempty (D.Tree δ) := by
  constructor
  · intro h
    exact ⟨D.point (D.base?.get h) δ⟩
  · rintro ⟨t⟩
    simp only [Decl.base?, Option.isSome_map, Option.isSome_attach, List.find?_isSome,
      List.mem_finRange, true_and, beq_iff_eq]
    refine inductionOn (fun _ => ∃ i : D.Index, (D.ctor i).children = 0) ?_ t
    intro i _ _ ih
    by_cases e : (D.ctor i).children = 0
    · exact ⟨i, e⟩
    · exact ih ⟨0, Nat.pos_of_ne_zero e⟩

theorem fold_unique {B : Type} (b : D.Branches δ B B) (f : D.Tree δ → B)
    (eqn : ∀ i p xs, f (D.node i p xs) = b i p (fun j => f (xs j))) :
    f = D.fold b := by
  funext t
  refine inductionOn (fun x => f x = D.fold b x) ?_ t
  intro i p xs ih
  rw [eqn, funext ih]
  rfl

end Silmaril.Logic.Lem.Core.Datatype.Proofs
