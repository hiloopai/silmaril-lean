module

public import Silmaril.SSA.IndexedProducts.Sequencing

public section

namespace Silmaril.Proofs.SSA.IndexedProducts

open Silmaril.SSA.IndexedProducts

universe u v
variable {M : Type u → Type v} [Monad M] [LawfulMonad M] {R : Type u}

theorem sequence_bind :
    ∀ {n} {A : Fin n → Type u} (t : ∀ i, M (A i)) (k : BProd A → M R),
      (sequence t >>= fun x => k (prodEquiv A x)) = (sequenceBinary t >>= k)
  | 0, _, _, k => (pure_bind _ _).trans (pure_bind _ k).symm
  | 1, _, _, _ => by simp only [sequence, sequenceBinary, bind_assoc, pure_bind]; rfl
  | _ + 2, A, t, k => by
    rw [sequence, sequenceBinary]
    simp only [bind_assoc, pure_bind]
    apply congrArg (t 0 >>= ·)
    funext x
    refine (sequence_bind (Fin.tail t) (fun xs => k (x, xs))).trans ?_
    exact congrArg (sequenceBinary (Fin.tail t) >>= ·) (funext fun xs => (pure_bind _ k).symm)

end Silmaril.Proofs.SSA.IndexedProducts
