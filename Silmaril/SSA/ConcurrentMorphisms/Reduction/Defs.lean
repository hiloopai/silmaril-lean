module

public import Silmaril.SSA.Krishnaswami.Par.GhostMoves.Thms

/-!
# Atomic replacement under interference

New rules over Neel Krishnaswami's *ssa-v2*, concurrent model §5.8.
See NOTICES/KrishnaswamiSSA for authorship and the pinned source revision.
-/

@[expose] public section

namespace SSA.ConcurrentMorphisms

open Nom SepAlg

/-- Every frame compatible with the implementation part fits the specification
part. In particular an intermediate state cannot expose a gap in ownership. -/
def Room {W : Type} [SepAlg W] (h u : W) : Prop :=
  ∀ g, (∃ w, Join h g w) → ∃ v, Join u g v

/-- A relation between trees at possibly different owned parts. The states,
atoms and return sort are shared. The action signatures may differ. -/
abbrev Comparison (𝔸 : Type) (S T : ActSig) (W X : Type) :=
  Finset 𝔸 → Tree S.R X → W → Tree T.R X → W → Prop

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  (M : Machine 𝔸 S W) (N : Machine 𝔸 T W)

/-- A primitive step before and after which the same frame fits. -/
def Framed (a : S.Act) (h g : W) (B : Finset 𝔸) (x : S.R a) (h' : W) : Prop :=
  ∃ w w', Join h g w ∧ M.Step (Tree.op a) w B (Tree.ret x) w' ∧ Join h' g w'

/-- A stepwise check of implementation (left) against specification (right).
Only the paired step may bind names. With a single atomic instruction on
the right this is a choice of linearization point. -/
inductive Rule (R : Comparison 𝔸 S T W X) : Comparison 𝔸 S T W X
  | done {s x h} : Rule R s (Tree.ret x) h (Tree.ret x) h
  | erase {s h u} {a : S.Act} {k : S.R a → Tree S.R X} {d : Tree T.R X}
      (room : Room h u) (known : supp u ⊆ s)
      (steps : ∀ g B x h', Disjoint B s → Framed M a h g B x h' →
        B = ∅ ∧ R s (k x) h' d u) :
      Rule R s (Tree.bind (Tree.op a) k) h d u
  | pair {s h u} {a : S.Act} {b : T.Act} {k : S.R a → Tree S.R X} {l : T.R b → Tree T.R X}
      (room : Room h u) (known : supp u ⊆ s) (support : FunSupports (↑s : Set 𝔸) l)
      (steps : ∀ g B x h', Disjoint B s → Framed M a h g B x h' →
        ∃ y u', Framed N b u g B y u' ∧ R (s ∪ B) (k x) h' (l y) u') :
      Rule R s (Tree.bind (Tree.op a) k) h (Tree.bind (Tree.op b) l) u
  | insert {s : Finset 𝔸} {h u} {c : Tree S.R X} {b : T.Act} {l : T.R b → Tree T.R X}
      (support : FunSupports (↑s : Set 𝔸) l)
      (steps : ∀ g, (∃ w, Join h g w) → ∃ y u', Framed N b u g ∅ y u' ∧ R s c h (l y) u') :
      Rule R s c h (Tree.bind (Tree.op b) l) u

/-- The least relation closed under `Rule`. The derivation is well founded.
It cannot justify divergence by erasing infinitely many steps. -/
inductive Reduces : Comparison 𝔸 S T W X
  | intro {s c h d u} {R : Comparison 𝔸 S T W X}
      (rule : Rule M N R s c h d u)
      (next : ∀ t e v f z, R t e v f z → Reduces t e v f z) : Reduces s c h d u

end SSA.ConcurrentMorphisms
