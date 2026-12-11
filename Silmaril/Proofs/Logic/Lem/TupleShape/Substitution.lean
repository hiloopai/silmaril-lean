module

public import Silmaril.Logic.Lem.TupleShape.Defs

public section
namespace Silmaril.Logic.Lem.TupleShape.Proofs

variable {α β : Type} {p : α → α → α} {q : β → β → β}
  {n m k l : Nat}

private theorem map_nest (f : α → β) (pair : ∀ a b, f (p a b) = q (f a) (f b))
    (x : α) (xs : List α) : f (nest p x xs) = nest q (f x) (xs.map f) := by
  induction xs generalizing x <;> simp [nest, *]

private theorem map_rebuild (f : α → β) (pair : ∀ a b, f (p a b) = q (f a) (f b))
    (c : Core.TypeCtor) (a : (Fin c.arity → α) → α) (b : (Fin c.arity → β) → β)
    (nom : ∀ ts, f (a ts) = b (fun i => f (ts i))) (ts : Fin c.arity → α) :
    f (rebuild p c a ts) = rebuild q c b (fun i => f (ts i)) := by
  unfold rebuild
  split
  · have eq : List.ofFn (fun i => f (ts i)) = (List.ofFn ts).map f := by simp [Function.comp_def]
    rw [eq]
    generalize List.ofFn ts = xs
    rcases xs with _ | ⟨x, _ | ⟨y, _ | ⟨z, zs⟩⟩⟩ <;> simp [pair, map_nest f pair, nom]
  · exact nom ts

theorem lower_subst (a : Core.Ty n) (σ : Fin n → Core.Ty m) :
    lower (a.subst σ) = (lower a).subst (fun i => lower (σ i)) := by
  induction a <;> simp only [lower, Core.Ty.subst, Core.mappedArgs_eq, *]
  case named c ws ts ih =>
    symm
    apply map_rebuild <;> intros <;> simp only [Core.Ty.subst, Core.mappedArgs_eq]

theorem symbolic_subst (a : Numeric.Ty n k) (τ : Fin n → Numeric.Ty m l) (σ : Fin k → Core.NumExpr l) :
    Symbolic.lower (a.subst τ σ) = (Symbolic.lower a).subst (fun i => Symbolic.lower (τ i)) σ := by
  induction a <;> simp only [Symbolic.lower, Numeric.Ty.subst, *]
  case named c ws ts ih =>
    symm
    apply map_rebuild <;> intros <;> rfl

theorem lower_erase (a : Numeric.Ty n k) (ν : Numeric.Assignment k) :
    lower (a.erase ν) = (Symbolic.lower a).erase ν := by
  induction a <;> simp only [lower, Symbolic.lower, Numeric.Ty.erase, Core.Ty.specialize, *]
  case named c ws ts ih =>
    symm
    apply map_rebuild <;> intros <;> rfl

theorem lower_ofCore (a : Core.Ty n) (τ : Fin n → Numeric.Ty m k) :
    Symbolic.lower (Numeric.Ty.ofCore τ a) = Numeric.Ty.ofCore (fun i => Symbolic.lower (τ i)) (lower a) := by
  induction a <;> simp only [lower, Symbolic.lower, Numeric.Ty.ofCore, *]
  case named c ws ts ih =>
    symm
    apply map_rebuild <;> intros <;> rfl

end Silmaril.Logic.Lem.TupleShape.Proofs
