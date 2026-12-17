module

public import Silmaril.SSA.LoopConversion.Rounds.Defs

import Silmaril.Proofs.SSA.LoopConversion.Rounds

/-! Whole-run simulation for model trees with no private name binders. -/

public section
universe u
namespace SSA.LoopConversion

open Nom SepAlg Machine

variable {A W X Y Z : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] [Nominal A Y] [Nominal A Z]

variable {M : Machine A S W} {s : Finset A} {I : X → W → Prop} {J : Z → W → Prop}
  {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {x : X} {y : Y} {z : Z} {w v r : W}

variable {R : X → W → Z → W → Prop}

/-- Only empty binders can occur in exits of a stable tree. -/
theorem noNames {e : Tree S.R X} {B : Finset A}
    (a : Acts (StableAct M) e) (run : M.Exits e w B x v) : B = ∅ :=
  Proofs.noNames a run

/-- Exact exit composition, without renaming representatives. -/
theorem bind_exit (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) {t : Finset A} (sk : FunSupports (↑t : Set A) k)
    (ae : Acts (StableAct M) e) (ak : ∀ a, Acts (StableAct M) (k a)) :
    M.Exits (Tree.bind e k) w ∅ y r ↔ ∃ a v, M.Exits e w ∅ a v ∧ M.Exits (k a) v ∅ y r :=
  Proofs.bind_exit he se sk ae ak

/-- Divergence can arise either in the prefix or after a completed run of it. -/
theorem bind_div (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) {t : Finset A} (sk : FunSupports (↑t : Set A) k)
    (ae : Acts (StableAct M) e) :
    M.Diverges (Tree.bind e k) w ↔
      M.Diverges e w ∨ ∃ a v, M.Exits e w ∅ a v ∧ M.Diverges (k a) v :=
  Proofs.bind_div he se sk ae

/-- Scope the safety check for a continuation to actual exits of the prefix. -/
theorem confined_bind (he : M.Equivariant) {e : Tree S.R X} {k : X → Tree S.R Y}
    (se : Supports (↑s : Set A) e) (hc : Confined M e w) (ak : ∀ a, Acts (StableAct M) (k a))
    (post : ∀ a v, M.Exits e w ∅ a v → ¬ M.Faults (k a) v) :
    Confined M (Tree.bind e k) w :=
  Proofs.confined_bind he se hc ak post

/-- The invariant excludes every reachable loop fault. -/
theorem confined_loop (he : M.Equivariant) (a : Body M s I c) (hx : I x w) :
    Confined M (Tree.dagger c x) w :=
  Proofs.confined_loop he a hx

/-- Match a finite exit starting at related entries with possibly different parts. -/
theorem match_exit (he : M.Equivariant) (a : Body M s I c) (b : Body M s J d)
    (rm : RoundMatch M R c d) (rel : R x w z v) (ex : M.Exits (Tree.dagger c x) w ∅ y r) :
    M.Exits (Tree.dagger d z) v ∅ y r :=
  Proofs.match_exit he a b rm rel ex

/-- Coinduct on the remaining divergent run, including immediate backedges. -/
theorem match_div (he : M.Equivariant) (a : Body M s I c) (b : Body M s J d)
    (rm : RoundMatch M R c d) (rel : R x w z v) (div : M.Diverges (Tree.dagger c x) w) :
    M.Diverges (Tree.dagger d z) v :=
  Proofs.match_div he a b rm rel div

end SSA.LoopConversion
