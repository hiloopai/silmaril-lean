module

public import Silmaril.SSA.KrishnaswamiRunEffects.Thread.EffREnd.Thms

/-!
# When a selected base step can be replayed

Silmaril proofs for **Neel Krishnaswami**'s *ssa-v2* effect clause
at `d3fc7e26a9140566dfc09284fab29b798806d60e`,
`notes/concurrent/invariant-safety.md` §§7.3 and 7.10.
See `docs/ssa/ssa-v2/deterministic-sequencing.md`.
-/

@[expose] public section

namespace SSA.RunEffects.DetSeq

universe u
open Nom

variable {A W : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

/-- An action can be replayed deterministically from the owned state, or
its selected step can be replaced by its reply without changing the state. -/
def Replayable (M : Machine A S W) : Prop :=
  ∀ (D : Finset A) (a : S.Act) (w : W) (B : Finset A) (z : S.R a) (w' : W),
    supp a ⊆ D → supp w ⊆ D → Disjoint B D → M.ActStep a w B z w' →
    (B = ∅ ∧ w' = w ∧ supp z ⊆ D) ∨
      (M.Det (Tree.op a) {w} ∧ supp w' ⊆ D ∪ supp z ∧
        ∀ π : FinPerm A, (∀ i ∈ D, π i = i) → π • z = z → ∀ i ∈ supp z, π i = i)

end SSA.RunEffects.DetSeq
