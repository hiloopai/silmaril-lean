module

public import Silmaril.SSA.IndexedProducts.Coherence
public import Silmaril.SSA.IndexedProducts.Effects

/-!
Split an ordered sequence between two adjacent fields. Iterate the split
over the rows, then identify the recursive offsets with Mathlib's
`finSigmaFinEquiv`. Counting the tail first in the addition makes the
successor case reduce without casts. Effects always run head first.
-/

public section

namespace Silmaril.Proofs.SSA.IndexedProducts.Rows

open Silmaril.SSA.IndexedProducts
open Silmaril.SSA.IndexedProducts renaming sequence → seqTuple

universe u v
variable {M : Type u → Type v} [Monad M] [LawfulMonad M] {R : Type u}

private def first {p q : Nat} (i : Fin p) : Fin (q + p) := ⟨i.val, by omega⟩
private def rest {q : Nat} (p : Nat) (i : Fin q) : Fin (q + p) := ⟨i.val + p, by omega⟩

private theorem seqSucc {n : Nat} {A : Fin (n + 1) → Type u}
    (t : ∀ i, M (A i)) (k : Tuple A → M R) :
    (seqTuple t >>= k) = (t 0 >>= fun x => seqTuple (Fin.tail t) >>= fun y => k (Fin.cons x y)) := by
  rw [seqTuple]
  simp only [bind_assoc, pure_bind]

private theorem seqAppend (p q : Nat) {A : Fin (q + p) → Type u} (t : ∀ i, M (A i))
    (k : Tuple (A ∘ first) → Tuple (A ∘ rest p) → M R) :
    (seqTuple t >>= fun x => k (fun i => x (first i)) (fun i => x (rest p i))) =
      (seqTuple (fun i => t (first i)) >>= fun x =>
        seqTuple (fun i => t (rest p i)) >>= k x) := by
  induction p with
  | zero =>
    simp only [seqTuple, pure_bind]
    apply congrArg (seqTuple t >>= ·)
    funext x
    exact congrArg (fun y => k y x) (Subsingleton.elim _ _)
  | succ p ih =>
    rw [seqSucc, seqSucc]
    apply congrArg (t 0 >>= ·)
    funext x
    refine Eq.trans ?_ (ih (Fin.tail t) (fun u v => k (Fin.cons x u) v))
    apply congrArg (seqTuple (Fin.tail t) >>= ·)
    funext y
    apply congrArg₂ k
    · funext i
      cases i using Fin.cases <;> rfl
    · rfl

private def count : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _ + 1, k => count (Fin.tail k) + k 0

private def slot : ∀ {n} (k : Fin n → Nat) (i : Fin n), Fin (k i) → Fin (count k)
  | 0, _, i => i.elim0
  | _ + 1, k, i =>
    Fin.cases first (fun a b => rest (k 0) (slot (Fin.tail k) a b)) i

private theorem seqRows {n : Nat} (k : Fin n → Nat)
    {A : Fin (count k) → Type u} (t : ∀ i, M (A i))
    (f : (∀ i j, A (slot k i j)) → M R) :
    (seqTuple t >>= fun a => f (fun i j => a (slot k i j))) =
      (seqTuple (fun i => seqTuple (fun j => t (slot k i j))) >>= f) := by
  induction n with
  | zero =>
    refine (pure_bind _ _).trans (Eq.trans ?_ (pure_bind _ f).symm)
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    let head := fun j : Fin (k 0) => t (first j)
    let tail := fun j : Fin (count (Fin.tail k)) => t (rest (k 0) j)
    let g := fun (x : ∀ j : Fin (k 0), A (first j))
      (y : ∀ j : Fin (count (Fin.tail k)), A (rest (k 0) j)) =>
        f (Fin.cons x (fun i j => y (slot (Fin.tail k) i j)))
    calc
      _ = (seqTuple t >>= fun a => g (fun i => a (first i)) (fun i => a (rest (k 0) i))) := by
        apply congrArg (seqTuple t >>= ·)
        funext a
        unfold g
        apply congrArg f
        funext i j
        cases i using Fin.cases <;> rfl
      _ = (seqTuple head >>= fun x => seqTuple tail >>= g x) :=
        seqAppend (k 0) (count (Fin.tail k)) t g
      _ = _ := by
        rw [seqSucc]
        apply congrArg (seqTuple head >>= ·)
        funext x
        exact ih (Fin.tail k) tail (fun y => f (Fin.cons x y))

private theorem count_eq {n} (k : Fin n → Nat) : count k = ∑ i, k i := by
  induction n with
  | zero => simp [count]
  | succ n ih => rw [count, ih, Fin.sum_univ_succ, Nat.add_comm]; rfl

private theorem slot_val {n} (k : Fin n → Nat) (i : Fin n) (j : Fin (k i)) :
    (slot k i j).val = ∑ l : Fin i.val, k (Fin.castLE i.isLt.le l) + j.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      change j.val = (∑ l : Fin 0, k (Fin.castLE _ l)) + j.val
      simp
    | succ i =>
      change (slot (Fin.tail k) i j).val + k 0 =
        (∑ l : Fin (i.val + 1), k (Fin.castLE _ l)) + j.val
      rw [ih (Fin.tail k) i j, Fin.sum_univ_succ]
      change _ + k 0 = (k 0 + ∑ l : Fin i.val, (Fin.tail k) (Fin.castLE i.isLt.le l)) + j.val
      omega

private theorem seqOrdered {n N} (k : Fin n → Nat) (e : ∀ i, Fin (k i) → Fin N)
    (h : N = count k) (he : ∀ i j, (e i j).val = (slot k i j).val)
    {A : Fin N → Type u} (t : ∀ i, M (A i)) (f : (∀ i j, A (e i j)) → M R) :
    (seqTuple t >>= fun a => f (fun i j => a (e i j))) =
      (seqTuple (fun i => seqTuple (fun j => t (e i j))) >>= f) := by
  subst N
  have heq : e = slot k := funext fun i => funext fun j => Fin.ext (he i j)
  subst e
  exact seqRows k t f

theorem sequence_rows {n} (k : Fin n → Nat) {A : Fin (∑ i, k i) → Type u}
    (t : ∀ i, M (A i)) (f : (∀ i j, row k A i j) → M R) :
    (seqTuple t >>= fun a => f (fun i j => a (finSigmaFinEquiv ⟨i, j⟩))) =
      (seqTuple (fun i => seqTuple (fun j => t (finSigmaFinEquiv ⟨i, j⟩))) >>= f) :=
  seqOrdered k (fun i j => finSigmaFinEquiv ⟨i, j⟩) (count_eq k).symm
    (fun i j => (finSigmaFinEquiv_apply ⟨i, j⟩).trans (slot_val k i j).symm) t f

theorem sequence_congr_bind {n} {A B : Fin n → Type u}
    (t : ∀ i, M (A i)) (s : ∀ i, M (B i)) (f : ∀ i, A i → B i)
    (h : ∀ i (g : B i → M R), (t i >>= fun x => g (f i x)) = (s i >>= g))
    (k : Tuple B → M R) :
    (seqTuple t >>= fun x => k (fun i => f i (x i))) = (seqTuple s >>= k) := by
  induction n with
  | zero =>
    simp only [seqTuple, pure_bind]
    exact congrArg k (Subsingleton.elim _ _)
  | succ n ih =>
    rw [seqSucc, seqSucc, ← h 0]
    apply congrArg (t 0 >>= ·)
    funext x
    refine Eq.trans ?_ (ih (Fin.tail t) (Fin.tail s) (Fin.tail f) (fun i => h i.succ)
      (fun y => k (Fin.cons (f 0 x) y)))
    apply congrArg (seqTuple (Fin.tail t) >>= ·)
    funext y
    apply congrArg k
    funext i
    cases i using Fin.cases <;> rfl

theorem sequenceBinary_rows {n} (k : Fin n → Nat) {A : Fin (∑ i, k i) → Type u}
    (t : ∀ i, M (A i)) (g : BProd (fun i => BProd (row k A i)) → M R) :
    (sequenceBinary t >>= fun a => g (groupProd k A a)) =
      (sequenceBinary (fun i => sequenceBinary (fun j => t (finSigmaFinEquiv ⟨i, j⟩))) >>= g) := by
  let f := fun (x : ∀ i j, row k A i j) => g (prodEquiv _ (fun i => prodEquiv _ (x i)))
  let r := fun i j => t (finSigmaFinEquiv ⟨i, j⟩)
  calc
    _ = (seqTuple t >>= fun a => g (groupProd k A (prodEquiv A a))) :=
      (sequence_bind t _).symm
    _ = (seqTuple t >>= fun a => f (fun i j => a (finSigmaFinEquiv ⟨i, j⟩))) := by
      apply congrArg (seqTuple t >>= ·)
      funext a
      simp only [groupProd, Equiv.trans_apply, Equiv.symm_apply_apply]
      rfl
    _ = (seqTuple (fun i => seqTuple (r i)) >>= f) := sequence_rows k t f
    _ = (seqTuple (fun i => sequenceBinary (r i)) >>= fun x => g (prodEquiv _ x)) :=
      sequence_congr_bind (fun i => seqTuple (r i)) (fun i => sequenceBinary (r i))
        (fun i => prodEquiv (row k A i)) (fun i => sequence_bind (r i)) (fun x => g (prodEquiv _ x))
    _ = _ := sequence_bind _ _

theorem bind_flattenSum {n} (k : Fin n → Nat) {A : Fin (∑ i, k i) → Type u}
    (t : M (BSum fun i => BSum (row k A i))) (f : ∀ i, A i → M R) :
    ((t >>= fun z => pure (flattenSum k A z)) >>= casesOn f) =
      (t >>= casesOn (fun i => casesOn (fun j => f (finSigmaFinEquiv ⟨i, j⟩)))) := by
  simp only [bind_assoc, pure_bind]
  apply congrArg (t >>= ·)
  refine sum_ext _ fun i => congrFun (sum_ext (row k A i) fun j x => ?_)
  simp only [flattenSum_inject, casesOn_inject]

end Silmaril.Proofs.SSA.IndexedProducts.Rows
