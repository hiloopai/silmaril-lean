module

public import Silmaril.Logic.Lem.Datatype.Positive.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Proofs
variable {H : Header} {G : Group H} {s : Field H}

theorem mem_positions (t : G.Seed s) (p : Pos t) : p ∈ positions t := by
  induction t with
  | atom => cases p; exact List.mem_singleton_self _
  | node _ _ xs ih | many _ xs ih =>
    obtain ⟨j, k⟩ := p
    exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map_of_mem (ih j k)⟩
  | pair _ _ l r =>
    cases p with
    | inl q => exact List.mem_append_left _ (List.mem_map_of_mem (l q))
    | inr q => exact List.mem_append_right _ (List.mem_map_of_mem (r q))

variable {V : H.Atom → Type} {A : Type}
  (ok : Uniform G) (param : ∀ a, uniform (.atom a) → V a = A)

theorem fill_split (t : G.Tree V s) (h : uniform s) :
    fill ok param (split ok param t h).1 (split ok param t h).2 h = t := by
  induction t with
  | atom a x =>
    exact congrArg (Group.Tree.atom a) ((Equiv.cast (param a h)).symm_apply_apply x)
  | node i c xs ih => exact congrArg (Group.Tree.node i c) (funext fun j => ih j (ok i c j))
  | pair _ _ l r => exact congrArg₂ Group.Tree.pair (l (Bool.and_eq_true_iff.mp h).1) (r (Bool.and_eq_true_iff.mp h).2)
  | many n _ ih => exact congrArg (Group.Tree.many n) (funext fun j => ih j h)

theorem split_fill (t : G.Seed s) (xs : Pos t → A) (h : uniform s) :
    split ok param (fill ok param t xs h) h = ⟨t, xs⟩ := by
  induction t with
  | atom a _ =>
    exact congrArg (Layer.atom a) ((Equiv.cast (param a h)).apply_symm_apply (xs ()))
  | node i c ts ih =>
    exact congrArg (Layer.node i c) (funext fun j => ih j (fun p => xs ⟨j, p⟩) (ok i c j))
  | pair t u l r =>
    refine (congrArg₂ Layer.pair (l (xs ∘ Sum.inl) (Bool.and_eq_true_iff.mp h).1)
      (r (xs ∘ Sum.inr) (Bool.and_eq_true_iff.mp h).2)).trans ?_
    exact congrArg (Sigma.mk _) (funext fun p => by cases p <;> rfl)
  | many n ts ih =>
    exact congrArg (Layer.many n) (funext fun j => ih j (fun p => xs ⟨j, p⟩) h)

end Silmaril.Logic.Lem.Datatype.Positive.Proofs
