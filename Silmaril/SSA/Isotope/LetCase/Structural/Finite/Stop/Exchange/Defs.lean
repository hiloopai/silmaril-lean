module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.Defs

/-! # Exchange of a bound slot to the newest position

`removeSlot Γ k` drops slot `k`; `exchangeFun Γ k` sends each slot of `Γ` to
its position in `(removeSlot Γ k).snoc (Γ.get k)`, the context with slot `k`
moved to the newest position, and `exchangeBack Γ k` is its inverse.
`nonAtoms Γ` counts the slots that are not atoms.
-/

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

/-- Whether a type is an atom. -/
def isAtom : Ty α → Bool
  | .base _ => true
  | _ => false

/-- The number of slots that are not atoms. -/
def nonAtoms : {n : Nat} → BoundCtx (Ty α) n → Nat
  | _, .nil => 0
  | _, .snoc β A => nonAtoms β + (if isAtom A then 0 else 1)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop
