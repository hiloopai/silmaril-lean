module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs

/-! # Exchange of a bound slot to the newest position -/

@[expose] public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop

variable {α : Type}

/-- Remove slot `k`. -/
def removeSlot : {n : Nat} → BoundCtx (Ty α) (n + 1) → Fin (n + 1) → BoundCtx (Ty α) n
  | 0, .snoc β _, _ => β
  | _ + 1, .snoc β A, k => Fin.cases β (fun j => (removeSlot β j).snoc A) k

/-- Where each slot goes when slot `k` is moved to the newest position. -/
def exchangeFun : {n : Nat} → BoundCtx (Ty α) (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1)
  | 0, .snoc _ _, _ => id
  | m + 1, .snoc β _, k =>
    Fin.cases (motive := fun _ => Fin (m + 2) → Fin (m + 2)) id
      (fun j => Fin.cases 1 (fun i =>
        Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun q => q.succ.succ) (exchangeFun β j i))) k

/-- The inverse of `exchangeFun`. -/
def exchangeBack : {n : Nat} → BoundCtx (Ty α) (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1)
  | 0, .snoc _ _, _ => id
  | m + 1, .snoc β _, k =>
    Fin.cases (motive := fun _ => Fin (m + 2) → Fin (m + 2)) id
      (fun j x => Fin.cases ((exchangeBack β j 0).succ)
        (fun x' => Fin.cases (motive := fun _ => Fin (m + 2)) 0
          (fun q => (exchangeBack β j q.succ).succ) x') x) k

theorem exchange_typed : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k i : Fin (n + 1)),
    ((removeSlot Γ k).snoc (Γ.get k)).get (exchangeFun Γ k i) = Γ.get i
  | 0, .snoc β A, k, i => by
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    rfl
  | m + 1, .snoc β A, k, i => by
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have ih := exchange_typed β j i
        change (((removeSlot β j).snoc A).snoc (β.get j)).get
          (Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun q => q.succ.succ)
            (exchangeFun β j i)) = β.get i
        revert ih
        cases exchangeFun β j i using Fin.cases with
        | zero => exact id
        | succ q => exact id

theorem exchange_back_to : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k i : Fin (n + 1)),
    exchangeBack Γ k (exchangeFun Γ k i) = i
  | 0, .snoc β A, k, i => rfl
  | m + 1, .snoc β A, k, i => by
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        have ih := exchange_back_to β j i
        change Fin.cases ((exchangeBack β j 0).succ)
          (fun x' => Fin.cases (motive := fun _ => Fin (m + 2)) 0
            (fun q => (exchangeBack β j q.succ).succ) x')
          (Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun q => q.succ.succ)
            (exchangeFun β j i)) = i.succ
        revert ih
        cases exchangeFun β j i using Fin.cases with
        | zero => intro ih; exact congrArg Fin.succ ih
        | succ q => intro ih; exact congrArg Fin.succ ih

theorem exchange_to_back : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k j : Fin (n + 1)),
    exchangeFun Γ k (exchangeBack Γ k j) = j
  | 0, .snoc β A, k, j => rfl
  | m + 1, .snoc β A, k, x => by
    cases k using Fin.cases with
    | zero => rfl
    | succ j =>
      cases x using Fin.cases with
      | zero =>
        have ih := exchange_to_back β j 0
        show Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun q => q.succ.succ)
          (exchangeFun β j (exchangeBack β j 0)) = 0
        rw [ih]
        rfl
      | succ x =>
        cases x using Fin.cases with
        | zero => rfl
        | succ q =>
          have ih := exchange_to_back β j q.succ
          change Fin.cases (motive := fun _ => Fin (m + 2)) 0 (fun q => q.succ.succ)
            (exchangeFun β j (exchangeBack β j q.succ)) = q.succ.succ
          rw [ih]
          rfl

/-- Move slot `k` to the newest position. -/
def exchange {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1)) :
    BoundCtx.Renaming Γ ((removeSlot Γ k).snoc (Γ.get k)) :=
  ⟨exchangeFun Γ k, exchange_typed Γ k⟩

/-- Move the newest slot back to position `k`. -/
def exchangeInv {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1)) :
    BoundCtx.Renaming ((removeSlot Γ k).snoc (Γ.get k)) Γ :=
  ⟨exchangeBack Γ k, fun j => by
    rw [← exchange_typed Γ k (exchangeBack Γ k j), exchange_to_back]⟩

/-- Whether a type is an atom. -/
def isAtom : Ty α → Bool
  | .base _ => true
  | _ => false

/-- The number of slots that are not atoms. -/
def nonAtoms : {n : Nat} → BoundCtx (Ty α) n → Nat
  | _, .nil => 0
  | _, .snoc β A => nonAtoms β + (if isAtom A then 0 else 1)

theorem atomic_of_nonAtoms : ∀ {n : Nat} {Γ : BoundCtx (Ty α) n}, nonAtoms Γ = 0 → Atomic Γ
  | _, .nil, _ => fun i => i.elim0
  | _, .snoc β A, h => by
    have hβ : nonAtoms β = 0 := by simp only [nonAtoms] at h; omega
    have hA : isAtom A = true := by
      simp only [nonAtoms] at h
      split at h
      · assumption
      · omega
    intro i
    cases i using Fin.cases with
    | zero =>
      cases A with
      | base a => exact ⟨a, rfl⟩
      | _ => cases hA
    | succ i => exact atomic_of_nonAtoms hβ i

theorem exists_nonAtom : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)), nonAtoms Γ ≠ 0 →
    ∃ k, isAtom (Γ.get k) = false
  | 0, .snoc β A, h => by
    cases β
    refine ⟨0, ?_⟩
    show isAtom A = false
    simp only [nonAtoms] at h
    split at h
    · simp at h
    · simpa using ‹¬isAtom A = true›
  | m + 1, .snoc β A, h => by
    by_cases hA : isAtom A = true
    · have : nonAtoms β ≠ 0 := by simpa [nonAtoms, hA] using h
      obtain ⟨k, hk⟩ := exists_nonAtom β this
      exact ⟨k.succ, hk⟩
    · exact ⟨0, show isAtom A = false by simpa using hA⟩

theorem nonAtoms_removeSlot : ∀ {n : Nat} (Γ : BoundCtx (Ty α) (n + 1)) (k : Fin (n + 1)),
    isAtom (Γ.get k) = false → nonAtoms (removeSlot Γ k) + 1 = nonAtoms Γ
  | 0, .snoc β A, k, h => by
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    change isAtom A = false at h
    simp [removeSlot, nonAtoms, h]
  | m + 1, .snoc β A, k, h => by
    cases k using Fin.cases with
    | zero =>
      change isAtom A = false at h
      simp [removeSlot, nonAtoms, h]
    | succ j =>
      have ih := nonAtoms_removeSlot β j h
      change nonAtoms ((removeSlot β j).snoc A) + 1 = nonAtoms β + _
      simp only [nonAtoms]
      omega

theorem nonAtoms_extend {R : Ty α} (s : Shape R) :
    ∀ {n : Nat} (Δ : BoundCtx (Ty α) n), nonAtoms (s.extend Δ).2 = nonAtoms Δ := by
  induction s with
  | atom a => intro n Δ; simp [Shape.extend, nonAtoms, isAtom]
  | unit => intro n Δ; rfl
  | pair s₁ s₂ ih₁ ih₂ => intro n Δ; exact (ih₁ _).trans (ih₂ Δ)
  | inl _ ih => exact ih
  | inr _ ih => exact ih

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
