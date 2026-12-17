module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffR.Thms

/-!
# Lower closure of determinacy under sequencing and iteration

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/invariant-safety.md`
§7.13 (F), revision `4bbdd91b34c43309239c59e0f09b17ada8e66c20`.
Silmaril formulation, 17 December 2026. See `docs/ssa/ssa-v2/determinacy-closure.md`.
-/

@[expose] public section

namespace SSA.RunEffects.DetClosure

universe u

open Nom SepAlg
open scoped ProdAlg

variable {N W F : Type u} [DecidableEq N] [Infinite N] {S : ActSig.{u}}
  [NomSepAlg N W] [Nominal N F] [∀ k, Nominal N (S.Arg k)] [∀ k, Nominal N (S.Ret k)]

/-- A predicate at all nominal result types, including the intermediate types of binds and loops. -/
abbrev Predicate (N W F : Type u) [DecidableEq N] [Infinite N] (S : ActSig.{u}) :=
  {X : Type u} → [Nominal N X] → Finset N → Tree (thrSigF N F S).R X → Part N W F → Prop

/-- The three clauses of (F). Each comparison can use private names. The first
clause packages that enlargement in Krishnaswami's original `Pool.DetR`. -/
inductive DetR (M : Machine N S W) (sem : F → Set (Part N W F)) :
    {X : Type u} → [Nominal N X] → Finset N → Tree (thrSigF N F S).R X → Part N W F → Prop
  | thr {X : Type u} [Nominal N X] {D p} {c : Tree (thrSigF N F S).R X} :
      Pool.DetR M sem D c p → DetR M sem D c p
  | seq {X Z : Type u} [Nominal N X] [Nominal N Z] {D K sd : Finset N} {p : Part N W F}
      {c : Tree (thrSigF N F S).R X} {v : Tree (thrSigF N F S).R Z}
      {k : Z → Tree (thrSigF N F S).R X} {Mid : Finset N → Set (Z × Part N W F)} :
      D ⊆ K → FunSupports (↑sd : Set N) k → sd ⊆ K →
      Pool.ValidRuns M sem Mid (fun _ => ∅) K v p → DetR M sem K v p →
      (∀ L z r, K ⊆ L → Supports (↑L : Set N) (Tree.ret z : Tree (thrSigF N F S).R Z) →
        supp r ⊆ L → (z, r) ∈ Mid L → DetR M sem L (k z) r) →
      Pool.LeRet M sem K c (Tree.bind v k) p → DetR M sem D c p
  | loop {X A : Type u} [Nominal N X] [Nominal N A] {D K sd : Finset N} {p : Part N W F}
      {c : Tree (thrSigF N F S).R X} {b : A → Tree (thrSigF N F S).R (X ⊕ A)}
      {J : Finset N → Set (A × Part N W F)} {a : A} :
      D ⊆ K → FunSupports (↑sd : Set N) b → sd ⊆ K → Monotone J →
      (∀ L x r, sd ⊆ L → Supports (↑L : Set N) (Tree.ret x : Tree (thrSigF N F S).R A) →
        (x, r) ∈ J L → Pool.ValidRuns M sem (fun H => sumPost Set.univ (J H)) (fun _ => ∅) L (b x) r) →
      (∀ L x r, sd ⊆ L → Supports (↑L : Set N) (Tree.ret x : Tree (thrSigF N F S).R A) →
        (x, r) ∈ J L → DetR M sem L (b x) r) →
      (a, p) ∈ J K → Pool.LeRet M sem K c (Tree.dagger b a) p → DetR M sem D c p

/-- Closure laws at a fixed machine and formula interpretation. Comparisons may
reserve extra names. The two composite rules apply to trees valid on runs. -/
structure Closed (M : Machine N S W) (sem : F → Set (Part N W F)) (P : Predicate N W F S) : Prop where
  single : ∀ {X : Type u} [Nominal N X] {D p} {c : Tree (thrSigF N F S).R X},
    Pool.DetR M sem D c p → P D c p
  lower : ∀ {X : Type u} [Nominal N X] {D K : Finset N} {p} {c d : Tree (thrSigF N F S).R X},
    D ⊆ K → Pool.LeRet M sem K c d p → P K d p → P D c p
  bind : ∀ {X Z : Type u} [Nominal N X] [Nominal N Z] {K sd : Finset N} {p}
    {v : Tree (thrSigF N F S).R Z} {k : Z → Tree (thrSigF N F S).R X} {Mid},
    FunSupports (↑sd : Set N) k → sd ⊆ K → Pool.ValidRuns M sem Mid (fun _ => ∅) K v p → P K v p →
    (∀ L z r, K ⊆ L → Supports (↑L : Set N) (Tree.ret z : Tree (thrSigF N F S).R Z) →
      supp r ⊆ L → (z, r) ∈ Mid L → P L (k z) r) →
    Pool.ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) K (Tree.bind v k) p → P K (Tree.bind v k) p
  dagger : ∀ {X A : Type u} [Nominal N X] [Nominal N A] {K sd : Finset N} {p}
    {b : A → Tree (thrSigF N F S).R (X ⊕ A)} {J : Finset N → Set (A × Part N W F)} {a},
    FunSupports (↑sd : Set N) b → sd ⊆ K → Monotone J →
    (∀ L x r, sd ⊆ L → Supports (↑L : Set N) (Tree.ret x : Tree (thrSigF N F S).R A) →
      (x, r) ∈ J L → Pool.ValidRuns M sem (fun H => sumPost Set.univ (J H)) (fun _ => ∅) L (b x) r) →
    (∀ L x r, sd ⊆ L → Supports (↑L : Set N) (Tree.ret x : Tree (thrSigF N F S).R A) →
      (x, r) ∈ J L → P L (b x) r) →
    (a, p) ∈ J K → Pool.ValidRuns M sem (fun _ => Set.univ) (fun _ => ∅) K (Tree.dagger b a) p →
    P K (Tree.dagger b a) p

end SSA.RunEffects.DetClosure
