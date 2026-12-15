module

public import Silmaril.SSA.Krishnaswami.Run.IterAgree.Thms
public import Silmaril.SSA.Krishnaswami.Run.Prefix.Thms
public import Silmaril.SSA.Krishnaswami.Run.Unique.Thms
public import Silmaril.SSA.Krishnaswami.Run.Behave.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Sim.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Simulation (lab-assertions-theory.md 3.11)

Let `c x : 𝓘_x ⟶ 𝒬 + 𝓘`, `d z : 𝓙_z ⟶ 𝒬 + 𝓙` and `m x : 𝓘_x ⟶↓ 𝓙`, with
`c x ; m̂ ≈ m x ; d` on `𝓘_x`, where `m̂ = [ret ∘ inl, x' ↦ m x' ; ret ∘ inr]`.  If `m` has one outcome, or
`c` has one outcome and `d` does not block, then `c† x ≈ m x ; d†` on `𝓘_x`.
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

section Sim

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

/-- `m̂ = [ret ∘ inl, x' ↦ m x' ; ret ∘ inr]` -/
noncomputable def hat (m : X → Tree S.R Z) : Y ⊕ X → Tree S.R (Y ⊕ Z) :=
  Sum.elim (fun y => Tree.ret (Sum.inl y))
    fun x => Tree.bind (m x) fun z => Tree.ret (Sum.inr z)

/-- The hypotheses of 3.11 other than (i) and (ii), for one frame `g`.  `D` is a finite set that
supports everything; every representative is taken with its names outside `D`. -/
structure SimHyp (M : Machine 𝔸 S W) (c : X → Tree S.R (Y ⊕ X)) (d : Z → Tree S.R (Y ⊕ Z))
    (m : X → Tree S.R Z) (Q : Set (Y × W)) (I : Set (X × W)) (J : Set (Z × W)) (g : W)
    (D : Finset 𝔸) : Prop where
  hE : M.Equivariant
  hI : M.NoInvent
  cs : FunSupports (↑D : Set 𝔸) c
  ds : FunSupports (↑D : Set 𝔸) d
  ms : FunSupports (↑D : Set 𝔸) m
  gs : supp g ⊆ D
  QI : Supports (↑D : Set 𝔸) (sumPost Q I)
  QJ : Supports (↑D : Set 𝔸) (sumPost Q J)
  Is : Supports (↑D : Set 𝔸) I
  Js : Supports (↑D : Set 𝔸) J
  hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)
  hd : ∀ z, M.Triple (d z) {h | (z, h) ∈ J} (sumPost Q J)
  hm : ∀ x, M.TripleTotal (m x) {h | (x, h) ∈ I} J
  sim : ∀ x, M.Agree (Tree.bind (c x) (hat m)) (Tree.bind (m x) d) {h | (x, h) ∈ I}

/-- A state with a part in the invariant at `x`, and the frame. -/
def SimGood (_M : Machine 𝔸 S W) (I : Set (X × W)) (g : W) (x : X) (w : W) : Prop :=
  ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I

end Sim

section Sim2

variable {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
  {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {D : Finset 𝔸} {g : W}

/-- `(z, v)` is represented in an outcome of `m x` from a good `(x, w)` from which the loop of `c`
can diverge. -/
def SimT (M : Machine 𝔸 S W) (c : X → Tree S.R (Y ⊕ X)) (m : X → Tree S.R Z) (I : Set (X × W))
    (g : W) (D : Finset 𝔸) (z : Z) (v : W) : Prop :=
  ∃ x w B, M.SimGood I g x w ∧ M.LoopDiverges c D x w ∧ M.Exits (m x) w B z v ∧ Disjoint B D

end Sim2

end Machine

end SSA
