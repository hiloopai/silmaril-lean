module

public import Silmaril.SSA.RoundSides.Transition.Thms
public import Silmaril.SSA.RoundSides.Receipt.Thms

/-! Record the actual actors, allocations and receipts of an SC run.
Neel Krishnaswami's T0 condition concerns a path. Bare reachability
forgets which thread took a step. -/

@[expose] public section

namespace SSA.Pool.RoundSides

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]

/-- The native state type of `Pool.sys`. -/
abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

/-- The information used for tracking in one native transition. -/
inductive Event (A W F X : Type u) where
  | thread (t : A) (made : Finset A)
  | observer (l : MvLbl A W F X)

/-- A single native transition retaining its actor and new names or observer label. -/
inductive Tick (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F X) :
    State S E → Event A W F X → State S E → Prop where
  | thread {D B N σ τ t q z} :
      FitsAt sem σ (E.part q) z → Step M sem σ (E.part q) t B N τ → Disjoint B (D ∪ supp z.1) →
      Tick M sem E (D, σ, q) (.thread t B) (D ∪ N ∪ supp z.1, τ, q)
  | observer {D B N σ τ q q' l acc z} :
      FitsAt sem σ (E.part q) z → E.move q B N l acc q' → Move sem σ (E.part q) l τ (E.part q') →
      Fits sem τ (E.part q') → Disjoint B (D ∪ supp z.1) →
      Tick M sem E (D, σ, q) (.observer l) (D ∪ N ∪ supp z.1, τ, q')

/-- Update the sides deterministically for this transition. -/
def advance (m : Sides A) (e : Event A W F X) (τ : Cfg A S W F X) : Sides A :=
  match e with
  | .thread t B => m.after t B τ
  | .observer l => m.add false l.made ∅

/-- Symmetric runs exclude selected returns. One-way runs can return,
subject only to the condition on actual run-token receipts. -/
def Guard (sem : F → Set (Part A W F)) (sym : Bool) (m : Sides A)
    (σ : Cfg A S W F X) (e : Event A W F X) (τ : Cfg A S W F X) : Prop :=
  match e with
  | .thread t _ => sym = true → t ∈ m.ids → t ∉ τ.out.dom
  | .observer l => sym = false → SafeReceipt sem m σ.toTbl l

/-- A finite native path with the intermediate states and labels retained.
The order in the list is chronological. -/
inductive Path (M : Machine A S W) (sem : F → Set (Part A W F)) (E : Env A W F X) :
    State S E → List (Event A W F X × State S E) → State S E → Prop where
  | nil (s) : Path M sem E s [] s
  | cons {s t u e es} : Tick M sem E s e t → Path M sem E t es u → Path M sem E s ((e, t) :: es) u

variable {E : Env A W F X}

/-- The selected descendants and the two cumulative sets of new entries. -/
def track (m : Sides A) : List (Event A W F X × State S E) → Sides A
  | [] => m
  | (e, s) :: es => track (advance m e s.2.1) es

/-- Check the guard along this particular path. No restriction on alternative executions. -/
def Admissible (sem : F → Set (Part A W F)) (sym : Bool) (m : Sides A) (s : State S E) :
    List (Event A W F X × State S E) → Prop
  | [] => True
  | (e, t) :: es => Guard sem sym m s.2.1 e t.2.1 ∧ Admissible sem sym (advance m e t.2.1) t es

/-- The extra invariant in the one-way induction concerns running entries only. -/
structure Maintained (sem : F → Set (Part A W F)) (E : Env A W F X)
    [MulAction (FinPerm A) E.Q] (D₀ : Finset A) (sym : Bool) (m : Sides A) (s : State S E) : Prop
    extends Invariant sem E D₀ sym m s where
  retained : sym = false → Retained sem m s.2.1

end SSA.Pool.RoundSides
