module

public import Silmaril.SSA.IndexedProducts.Effects
public import Silmaril.SSA.IndexedProducts.Coherence
import Silmaril.Proofs.SSA.IndexedProducts.Rows

/-!
# Ordered flattening with effects

All equations compare monadic computations, including the continuation.
Only contiguous grouping in the order of `finSigmaFinEquiv` is used.
-/

@[expose] public section

namespace Silmaril.SSA.IndexedProducts

universe u v
variable {M : Type u → Type v} [Monad M] [LawfulMonad M] {R : Type u} {n : Nat}

/-- A componentwise change of representation that agrees under every continuation
lifts to an entire ordered sequence. The result type of the continuation is fixed. -/
theorem sequence_congr_bind {A B : Fin n → Type u}
    (t : ∀ i, M (A i)) (s : ∀ i, M (B i)) (f : ∀ i, A i → B i)
    (h : ∀ i (g : B i → M R), (t i >>= fun x => g (f i x)) = (s i >>= g))
    (k : Tuple B → M R) :
    (sequence t >>= fun x => k (fun i => f i (x i))) = (sequence s >>= k) :=
  Silmaril.Proofs.SSA.IndexedProducts.Rows.sequence_congr_bind t s f h k

/-- Pure field maps can run after their own field or after collecting the tuple. -/
theorem sequence_map_bind {A B : Fin n → Type u}
    (t : ∀ i, M (A i)) (f : ∀ i, A i → B i) (k : Tuple B → M R) :
    (sequence t >>= fun x => k (fun i => f i (x i))) =
      (sequence (fun i => t i >>= fun x => pure (f i x)) >>= k) :=
  sequence_congr_bind t _ f (fun _ _ => by simp only [bind_assoc, pure_bind]) k

variable (k : Fin n → Nat) {A : Fin (∑ i, k i) → Type u}

/-- Sequencing flat fields and then partitioning gives the same computation as
sequencing within each row and sequencing the rows. Row lengths may differ or be zero. -/
theorem sequence_rows (t : ∀ i, M (A i)) (f : (∀ i j, row k A i j) → M R) :
    (sequence t >>= fun a => f (fun i j => a (finSigmaFinEquiv ⟨i, j⟩))) =
      (sequence (fun i => sequence (fun j => t (finSigmaFinEquiv ⟨i, j⟩))) >>= f) :=
  Silmaril.Proofs.SSA.IndexedProducts.Rows.sequence_rows k t f

/-- The same comparison for the unpadded binary expansions at both levels. -/
theorem sequenceBinary_rows (t : ∀ i, M (A i)) (g : BProd (fun i => BProd (row k A i)) → M R) :
    (sequenceBinary t >>= fun a => g (groupProd k A a)) =
      (sequenceBinary (fun i => sequenceBinary (fun j => t (finSigmaFinEquiv ⟨i, j⟩))) >>= g) :=
  Silmaril.Proofs.SSA.IndexedProducts.Rows.sequenceBinary_rows k t g

/-- Flattening the tag and dispatching once agrees with nested case analysis.
No other branch is evaluated. -/
theorem bind_flattenSum (t : M (BSum fun i => BSum (row k A i))) (f : ∀ i, A i → M R) :
    ((t >>= fun z => pure (flattenSum k A z)) >>= casesOn f) =
      (t >>= casesOn (fun i => casesOn (fun j => f (finSigmaFinEquiv ⟨i, j⟩)))) :=
  Silmaril.Proofs.SSA.IndexedProducts.Rows.bind_flattenSum k t f

end Silmaril.SSA.IndexedProducts
