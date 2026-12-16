module

public import Silmaril.SSA.Refinement.OpenLock.Whole.Thms
public import Silmaril.SSA.Refinement.OpenLock.Standard.Thms
import Silmaril.Proofs.SSA.Refinement.OpenLock.Whole.Standard

/-!
# Exact share conditions for the standard G4 programs

Independent proofs on Neel Krishnaswami's standard SC model, *ssa-v2*,
`notes/concurrent/refinement.md` §§4.3, 4.9, 4.11 at
`e62cbca451533ba53a47f62ce5b214cf3ce59a7f`. All domain premises are discharged.
-/

public section

namespace SSA.Refinement.OpenLock.Whole

open Nom SepAlg Pool Ref SSA.Std OpenLock.Standard
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {ℓ m : A} {D : Finset A}
  {Sp : Finset A → Set (Part A (Heap A) (Fml A))}
  {p a b : Part A (Heap A) (Fml A)} {cl cm : LCell (Fml A)}

/-- Four-clause equivalence at any two unheld shares, even with a frame. -/
theorem two_four (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (jl : Join a (cell (Heap A) ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell (Heap A) m cm) p) :
    EquivSRev (modelD16 A).Mt (thrD16 A).sem Sp D
      (forward.den (locks ℓ m)) (backward.den (locks ℓ m)) p :=
  Proofs.two_four ne hl hm l jl k jm

/-- With either whole share, the five-clause equivalence holds with a frame. -/
theorem two_full (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (jl : Join a (cell (Heap A) ℓ cl) p)
    (k : cm.held = false) (jm : Join b (cell (Heap A) m cm) p)
    (one : cl.q = 1 ∨ cm.q = 1) :
    NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem Sp D
      (forward.den (locks ℓ m)) (backward.den (locks ℓ m)) p :=
  Proofs.two_full ne hl hm l jl k jm one

/-- For the two-cell part, either lock being whole is necessary and sufficient for
the forward inclusion of stuck endpoints and for five-clause equivalence. -/
theorem two_iff (ne : ℓ ≠ m) (hl : ℓ ∈ D) (hm : m ∈ D)
    (l : cl.held = false) (k : cm.held = false) (ok : emp ∈ (thrD16 A).sem cl.fml) :
    let x := forward.den (locks ℓ m)
    let y := backward.den (locks ℓ m)
    let p := cell2 (Heap A) ℓ cl m cm
    (ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1 ∨ cm.q = 1) ∧
    (NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1 ∨ cm.q = 1) :=
  Proofs.two_iff ne hl hm l k ok

/-- The forward four-clause comparison holds at any unheld share. -/
theorem n1_four (γ : Inputs A) (h : γ.2 ∈ D)
    (l : cl.held = false) (j : Join a (cell (Heap A) γ.2 cl) p) :
    LeSRev (modelD16 A).Mt (thrD16 A).sem Sp D (n1L.den γ) (n1R.den γ) p :=
  Proofs.n1_four γ h l j

/-- Whole ownership suffices for the five-clause equality, even with a frame. -/
theorem n1_full (γ : Inputs A) (h : γ.2 ∈ D) {R : Fml A}
    (full : Join a (cell (Heap A) γ.2 (LCell.full false R)) p) :
    NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem Sp D (n1L.den γ) (n1R.den γ) p :=
  Proofs.n1_full γ h full

/-- At a single cell, the two N1 arms agree exactly at share one.
The formula may be the heap invariant of N1. The part varies with the share. -/
theorem n1_iff (γ : Inputs A) (h : γ.2 ∈ D) (l : cl.held = false) :
    let x := n1L.den γ
    let y := n1R.den γ
    let p := cell (Heap A) γ.2 cl
    (ShowsStuckS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1) ∧
    (NoFault.EquivS (modelD16 A).Mt (thrD16 A).sem (fun _ => ∅) D x y p ↔ cl.q = 1) :=
  Proofs.n1_iff γ h l

end SSA.Refinement.OpenLock.Whole
