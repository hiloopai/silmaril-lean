module

public import Silmaril.SSA.KrishnaswamiRunSafety.Thread.PoolLeR.Thms

/-!
# Scripts of SC pool runs

Silmaril definitions for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/refinement.md` §4.15, Unif at the pool (T1–3).
-/

@[expose] public section
namespace SSA.PoolScripts

universe u

open Nom SepAlg Pool
open scoped ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A]
  [NomSepAlg A W] [Nominal A F] [Nominal A X]

/-- One move as seen by the selected pool. A sibling step has `outside = none`.
An ambient move retains its original mark, even when the projected label is quiet. -/
structure Line (A W F X : Type u) where
  made : Finset A
  learnt : Finset A
  label : MvLbl A W F X
  outside : Option Bool

/-- The frame before each move and the move template. A finite script disables
the positions beyond its word. No sibling tree or hidden state is stored. -/
structure Script (A W F X : Type u) where
  frame : ℕ → Part A W F
  line : ℕ → Line A W F X
  active : ℕ → Prop

/-- The names the observer can have acquired. The scheduler's learnt set
is deliberately absent. It can contain names private to the pool. -/
noncomputable def Script.seen (w : Script A W F X) (D : Finset A) : ℕ → Finset A
  | 0 => D
  | i+1 => w.seen D i ∪ (w.line i).made ∪ (w.line i).label.given

/-- Explicit no-invention test on the visible part and label of each move. -/
structure Visible (w : Script A W F X) (D : Finset A) : Prop where
  initial : Supports (↑D : Set A) (w.frame 0)
  known : ∀ i, w.active i → (w.line i).made ⊆ (w.line i).learnt
  fresh : ∀ i, w.active i → (w.line i).label.made ⊆ (w.line i).made
  part : ∀ i, w.active i → Supports (↑(w.seen D (i+1)) : Set A) (w.frame (i+1))
  label : ∀ i, w.active i → Supports (↑(w.seen D (i+1)) : Set A) (w.line i).label

/-- Keys of the map are positions in the template. Only its values are live names. -/
structure Cursor (A W F : Type u) where
  pos : ℕ
  part : Part A W F
  image : A → Option A

instance : MulAction (FinPerm A) (Cursor A W F) where
  smul π v := ⟨v.pos, π • v.part, fun a => π • v.image a⟩
  one_smul v := congrArg₂ (Cursor.mk v.pos) (one_smul _ _) (funext fun _ => one_smul _ _)
  mul_smul π ρ v :=
    congrArg₂ (Cursor.mk v.pos) (mul_smul π ρ _) (funext fun _ => mul_smul π ρ _)

/-- The literal position before renaming any names. -/
noncomputable def Script.atPos (w : Script A W F X) (D : Finset A) (i : ℕ) : Cursor A W F :=
  ⟨i, w.frame i, fun a => if a ∈ w.seen D i then some a else none⟩

/-- One template per position, with a common renaming for the two endpoints
and the event. Every read is marked, even a sibling action. -/
inductive Read (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) :
    Cursor A W F → Finset A → Finset A → MvLbl A W F X → Bool → Cursor A W F → Prop
  | mk (i : ℕ) (π : FinPerm A) (live : w.active i) (ok : allow π) :
      Read w D allow (π • w.atPos D i) ((w.line i).made.map π.toEmbedding)
        ((w.line i).learnt.map π.toEmbedding) (π • (w.line i).label) true (π • w.atPos D (i+1))

/-- Test the script in Krishnaswami's actual pool semantics. -/
def Script.env (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) : Pool.Env A W F X :=
  ⟨Cursor A W F, Cursor.part, Read w D allow⟩

instance (w : Script A W F X) (D : Finset A) (allow : FinPerm A → Prop) :
    MulAction (FinPerm A) (w.env D allow).Q :=
  inferInstanceAs (MulAction (FinPerm A) (Cursor A W F))

/-- Exact replay, with no change of names. -/
abbrev Script.literal (w : Script A W F X) (D : Finset A) := w.env D (· = 1)

/-- Equivariant test for the order on runs. -/
abbrev Script.test (w : Script A W F X) (D : Finset A) := w.env D (fun π => ∀ a ∈ D, π a = a)

end SSA.PoolScripts
