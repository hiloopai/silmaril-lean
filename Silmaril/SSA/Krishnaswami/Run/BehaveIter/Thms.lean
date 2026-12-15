module

public import Silmaril.SSA.Krishnaswami.Run.BehaveSeq.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.BehaveIter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/BehaveIter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Behavioural properties: iteration (lab-assertions-theory.md 4.4)

Let `c x : 𝓘_x ⟶ 𝒬 + 𝓘` for every `x`.  `Nb.dagger`, `Det.dagger`, `Ro.dagger`: if `Ψ(𝓘_x, c x)` for every `x`,
then `Ψ(𝓘_x, c† x)` for every `x`.  For `Ψ_nb` the set is `D₀ ∪ supp x` in both.

`dagger_nonempty`: if no `out(c x, w)` at a good state is empty, no `out(c† x, w)` is.  The paper
proof builds a trajectory by dependent choice.  Here the good states from which `c†` has no
exit are shown to be a set `𝓓` of 3.8 (c).
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

section Supp

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {X Y : Type*} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem supp_inl (y : Y) : supp (𝔸 := 𝔸) (Sum.inl y : Y ⊕ X) = supp y :=
  proof_supp_inl y

theorem supp_inr (x : X) : supp (𝔸 := 𝔸) (Sum.inr x : Y ⊕ X) = supp x :=
  proof_supp_inr x

end Supp

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem OneOut.of_exit {e : Tree S.R Z} {w : W} (h : M.OneOut e w) {B : Finset 𝔸} {z : Z}
    {w₁ : W} (hex : M.Exits e w B z w₁) :
    ¬ M.Diverges e w ∧ ∀ o', M.ExitsTo e w o' → o' = Res.mk B (z, w₁) :=
  OneOut.proof_of_exit h hex

variable {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)}
  {sc sQ sQI D : Finset 𝔸} {g : W}

/-- If no `out(c x, w)` at a good state is empty, then `c† x` diverges from a good state from
which it has no exit. -/
theorem dagger_nonempty (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hne : ∀ x h g w, (x, h) ∈ I → SepAlg.Join h g w →
      M.Diverges (c x) w ∨ ∃ o, M.ExitsTo (c x) w o)
    {x : X} {h w : W} (hh : (x, h) ∈ I) (hj : SepAlg.Join h g w)
    (hno : ∀ o, ¬ M.ExitsTo (Tree.dagger c x) w o) : M.Diverges (Tree.dagger c x) w :=
  proof_dagger_nonempty hE hcs hQI hc hne hh hj hno

/-- With deterministic rounds, a run of rounds that exits is the only run of `c† x`. -/
theorem RExits.unique (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hdet : ∀ x, M.Det (c x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      ¬ M.Diverges (Tree.dagger c x) w ∧ ∀ B' y' w'', M.Exits (Tree.dagger c x) w B' y' w'' →
        Res.mk B' (y', w'') = Res.mk B (y, w') :=
  RExits.proof_unique hE hI hcs hQI hc hdet hD h

/-- 4.4 for `Ψ_det`. -/
theorem Det.dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hdet : ∀ x, M.Det (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Det (Tree.dagger c x) {h | (x, h) ∈ I} :=
  Det.proof_dagger hE hI hcs hQ hQI hc hdet x

/-- With read-only rounds, a run of rounds that exits leaves the state as it was and makes no
name private. -/
theorem RExits.ro (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hro : ∀ x, M.Ro (c x) {h | (x, h) ∈ I}) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExits c D e w B y w') :
    ∀ x, e = c x → (∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I) →
      w' = w ∧ Disjoint B (supp (y, w')) :=
  RExits.proof_ro hI hcs hQI hc hro hD h

/-- 4.4 for `Ψ_ro`. -/
theorem Ro.dagger (hE : M.Equivariant) (hI : M.NoInvent)
    (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hro : ∀ x, M.Ro (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Ro (Tree.dagger c x) {h | (x, h) ∈ I} :=
  Ro.proof_dagger hE hI hcs hQ hQI hc hro x

/-- The support clause of `Ψ_nb`, along a run of rounds. -/
theorem RExitsG.nb {D₀ : Finset 𝔸} (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hnb : ∀ x, M.Nb (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I})
    {e : Tree S.R (Y ⊕ X)} {w w' : W} {B : Finset 𝔸} {y : Y} (h : M.RExitsG c D e w B y w') :
    ∀ x h₀, e = c x → (x, h₀) ∈ I → SepAlg.Join h₀ g w →
      D₀ ∪ supp x ∪ supp h₀ ∪ supp g ∪ sQI ⊆ D →
      ∃ h', SepAlg.Join h' g w' ∧ supp (y, h') ⊆ D₀ ∪ supp x ∪ supp h₀ ∪ B :=
  RExitsG.proof_nb hQI hc hnb h

/-- 4.4 for `Ψ_nb`.  Uses (W1). -/
theorem Nb.dagger (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} (hcs : FunSupports (↑sc : Set 𝔸) c) (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    (hnb : ∀ x, M.Nb (D₀ ∪ supp x) (c x) {h | (x, h) ∈ I}) (x : X) :
    M.Nb (D₀ ∪ supp x) (Tree.dagger c x) {h | (x, h) ∈ I} :=
  Nb.proof_dagger hE hW1 hcs hQ hQI hc hnb x

end Machine

end SSA
