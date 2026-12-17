module

public import Silmaril.SSA.Krishnaswami.Thread.PoolRename.Thms

/-!
# Private names at the interface of an SC pool

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q]

/-- A state of Krishnaswami's pool system. -/
abbrev State (S : ActSig.{u}) (E : Env A W F X) := Finset A × Cfg A S W F X × E.Q

/-- Track an atom until either side can be supported without it. -/
def retained (s : State S E) (I : Set A) : Set A :=
  {i ∈ I | ¬ Supports (↑(s.1.erase i) : Set A) s.2.1 ∧
            ¬ Supports (↑(s.1.erase i) : Set A) s.2.2}

/-- Neither the label nor the new observer part needs the tracked atom. -/
def avoids (i : A) (l : MvLbl A W F X) (t : State S E) : Prop :=
  Supports (↑(t.1.erase i) : Set A) l ∧ Supports (↑(t.1.erase i) : Set A) (E.part t.2.2)

/-- The original pool, with a shrinking set of tracked names. Keep
all steps and exactly those moves that avoid the still-shared names.
No name is made or reserved by this test. -/
def watch (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] : Sys (State S E × Set A) where
  bot u := (sys M sem E).bot u.1
  step u v := (sys M sem E).step u.1 v.1 ∧ v.2 = retained u.1 u.2
  move u b v := EMove sem E.part (fun q B N l q' => E.move q B N l b q' ∧
    ∀ i ∈ retained u.1 u.2, avoids i l v.1) u.1 v.1 ∧ v.2 = retained u.1 u.2

/-- A finite path with an infinitely marked extension. The atom is
essential to both sides through the state just before its exposure. -/
inductive Exposed (M : Machine A S W) (sem : F → Set (Part A W F))
    (E : Env A W F X) [MulAction (FinPerm A) E.Q] (i : A) : State S E → Prop
  | now {s b t} : i ∈ retained s Set.univ →
      EMove sem E.part (fun q B N l q' => E.move q B N l b q' ∧ ¬ avoids i l t) s t →
      (sys M sem E).Inf t → Exposed M sem E i s
  | pre {s t} : i ∈ retained s Set.univ → (sys M sem E).tr s t →
      Exposed M sem E i t → Exposed M sem E i s

end SSA.Pool.UniformSwap.Contact
