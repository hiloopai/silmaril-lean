module

public import Silmaril.SSA.Krishnaswami.Run.ComposeEnd.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.Triple

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Triple.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Triples compose (lab-assertions-theory.md 3.6 (a), (b))

For an equivariant machine, a tree `c` and postconditions `𝒬`, `𝒬'` with finite supports.  The
machine may invent names: (I8) is not a hypothesis.

* `Triple.exits`, 3.6 (a): if `c : S ⟶ 𝒬`, then every run of `c` that exits, from `h · g` with
  `h ∈ S`, with names avoiding `g` and `𝒬`, exits at an `x` in a state `h₁ · g` with `(x, h₁) ∈ 𝒬`.
* `Triple.bind`, 3.6 (b): if `c : S ⟶ 𝒬` and `d x : 𝒬_x ⟶ 𝒬'` for every `x`, then `c ; d : S ⟶ 𝒬'`.
* `TripleTotal.bind`: the same with `⟶↓`.
* `Triple.ret`: `ret x` keeps what holds.

Not here: the frame rule, 3.6 (c).
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- 3.6 (a). -/
theorem Triple.exits {c : Tree S.R X} {P : Set W} {Q : Set (X × W)} (hT : M.Triple c P Q)
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) {h g w w' : W} (hh : h ∈ P)
    (hj : SepAlg.Join h g w) {B : Finset 𝔸} {x : X} (hex : M.Exits c w B x w')
    (hB : Disjoint B (supp g ∪ sQ)) : ∃ h₁, SepAlg.Join h₁ g w' ∧ (x, h₁) ∈ Q :=
  Triple.proof_exits hT hQ hh hj hex hB

/-- `ret x` keeps what holds. -/
theorem Triple.ret {x : X} {P : Set W} {Q : Set (X × W)} {sQ : Finset 𝔸}
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hP : ∀ h ∈ P, (x, h) ∈ Q) :
    M.Triple (Tree.ret x) P Q :=
  Triple.proof_ret hQ hP

/-- 3.6 (b). -/
theorem Triple.bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hc : M.Triple c P Q)
    (hd : ∀ x, M.Triple (d x) {h | (x, h) ∈ Q} Q') : M.Triple (Tree.bind c d) P Q' :=
  Triple.proof_bind hE hs hQ hQ' hc hd

/-- 3.6 (b), total. -/
theorem TripleTotal.bind (hE : M.Equivariant) {c : Tree S.R X}
    {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)} {Q' : Set (Y × W)} {s sQ sQ' : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQ' : Supports (↑sQ' : Set 𝔸) Q') (hc : M.TripleTotal c P Q)
    (hd : ∀ x, M.TripleTotal (d x) {h | (x, h) ∈ Q} Q') :
    M.TripleTotal (Tree.bind c d) P Q' :=
  TripleTotal.proof_bind hE hs hQ hQ' hc hd

end Machine

end SSA
