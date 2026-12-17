module

public import Silmaril.SSA.RAOpenRuns.Transfer.Defs
import Silmaril.Proofs.SSA.RAOpenRuns.Transfer

/-! Ownership equations for Neel Krishnaswami’s pool and observer moves. -/

public section

namespace SSA.RAOpenRuns

open Nom SepAlg Pool RAV
open scoped ProdAlg

variable {A W Mem F X : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] [NomSepAlg A Mem]
  [Nominal A F] [Nominal A X] {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W} {sem : F → Set (Part A W F)}
variable {σ σ' : Cfg A S W F X} {g g' p p' z : Part A W F} {T : Tbl A W F}
  {i : Slot A} {l : Pool.Lbl A W F} {r : Transfer A}
variable {t a : A} {B N : Finset A}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Every synchronizing move transfers exactly the indicated resources. -/
theorem observer_moves {m : MvLbl A W F X} (h : Move sem σ g m σ' g')
    (hr : observerRoute σ m = some r) : r.Moves (owned σ g) (owned σ' g') :=
  Proofs.observer_moves h hr

omit [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
/-- The instruction and its fresh name determine the transfer, even at empty parts. -/
theorem thread_moves (s : Step M sem σ g t B N σ') (hf : FitsAt sem σ g z)
    (hn : B = ∅ ∨ B = {a}) (hr : threadRoute σ t a = some r) :
    r.Moves (owned σ g) (owned σ' g) :=
  Proofs.thread_moves s hf hn hr

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Inactive slots carry no memory. -/
theorem outside (hi : i ∉ σ.slots) : owned σ g i = emp :=
  Proofs.outside hi

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- The erased whole is the product of the memory components. -/
theorem product {s : Finset (Slot A)} (h : BigJoin (σ.part g) s z) : BigJoin (owned σ g) s z.1 :=
  Proofs.product h

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- A synchronization changes no part of the whole model state. -/
theorem conserved {z' : Part A W F} (h : r.Moves (owned σ g) (owned σ' g'))
    (h₁ : BigJoin (σ.part g) σ.slots z) (h₂ : BigJoin (σ'.part g') σ'.slots z') : z.1 = z'.1 :=
  Proofs.conserved h h₁ h₂

end SSA.RAOpenRuns
