module

public import Silmaril.SSA.Krishnaswami.Thread.PiSafe.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/SegNames.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Predicates on segments, and names (notes/concurrent/model.md 5.12)

The rule `∃` forgets the names of a witness.  For `π`-safety that asks two more things of a
predicate on segments, beside the laws of `Thread/PiSafe.lean`.

* `SegNames Ψ`: `Ψ` is equivariant, and names that are not names of the tree or of the part can be
  forgotten.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable (M : Machine 𝔸 S W)

/-- What is asked of a predicate on segments about names. -/
structure SegNames (Ψ : SegPred M) : Prop where
  /-- it is equivariant -/
  smul : ∀ {Z : Type u} [Nominal 𝔸 Z] (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z} {h : W},
    Ψ Z D c h → Ψ Z (D.map π.toEmbedding) (π • c) (π • h)
  /-- names that are not names of the tree or of the part can be forgotten -/
  forget : ∀ {Z : Type u} [Nominal 𝔸 Z] {D s : Finset 𝔸} {c : Tree S.R Z} {h : W},
    Supports (↑D : Set 𝔸) c → supp h ⊆ D → Ψ Z (D ∪ s) c h → Ψ Z D c h

end Machine

end SSA
