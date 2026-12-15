module

public import Silmaril.SSA.Krishnaswami.Run.Iter.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Run.Iter

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Iter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

variable {M}

/-- A support of `ret (inr x)` contains the names of `x`. -/
theorem supp_subset_of_supports_ret_inr {s : Finset 𝔸} {x : X}
    (h : Supports (↑s : Set 𝔸) (Tree.ret (Sum.inr x) : Tree S.R (Y ⊕ X))) : supp x ⊆ s :=
  proof_supp_subset_of_supports_ret_inr h

section Dagger

variable {c : X → Tree S.R (Y ⊕ X)} {Q : Set (Y × W)} {I : Set (X × W)} {sc sQI : Finset 𝔸}
  {g : W} {D : Finset 𝔸}

/-- What remains of the loop after `e`, which is what remains of one round. -/
local notation "res" e:max => Tree.bind e (Sum.elim Tree.ret (Tree.dagger c))

/-- Silent rounds keep the invariant. -/
theorem silent_inv (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {x x' : X} {w : W} (hs : Tree.Silent c x x') (hx : ∃ h, SepAlg.Join h g w ∧ (x, h) ∈ I)
    (hxD : supp x ⊆ D) : (∃ h, SepAlg.Join h g w ∧ (x', h) ∈ I) ∧ supp x' ⊆ D :=
  proof_silent_inv hcs hQI hc hD hs hx hxD

/-- If `e ; [ret, c†]` is not `⊥`, then `e` can be taken not to be `ret (inr _)`. -/
theorem normalize (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (hD : supp g ∪ sQI ∪ sc ⊆ D)
    {e : Tree S.R (Y ⊕ X)} {w : W} {s : Finset 𝔸} (hne : res e ≠ ⊥)
    (hg : M.Good g (sumPost Q I) D e w) (hs : Supports (↑s : Set 𝔸) e) (hsD : s ⊆ D) :
    ∃ (e' : Tree S.R (Y ⊕ X)) (s' : Finset 𝔸), res e = res e' ∧ M.Good g (sumPost Q I) D e' w ∧
      Supports (↑s' : Set 𝔸) e' ∧ s' ⊆ D ∧ ∀ x', e' ≠ Tree.ret (Sum.inr x') :=
  proof_normalize hcs hQI hc hD hne hg hs hsD

/-- A run of `e ; [ret, c†]` that exits, for a good `e`, exits in `𝒬`. -/
theorem exits_res (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    {D : Finset 𝔸} {t : Tree S.R Y} {w w' : W} {B : Finset 𝔸} {y : Y}
    (h : M.ExitsAv D t w B y w') :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → M.Good g (sumPost Q I) D e w →
      Supports (↑s : Set 𝔸) e → s ⊆ D → supp g ∪ sQI ∪ sc ⊆ D →
      ∃ h₁, SepAlg.Join h₁ g w' ∧ (y, h₁) ∈ Q :=
  proof_exits_res hcs hQI hc h

/-- No run of `e ; [ret, c†]`, for a good `e`, faults. -/
theorem not_faults_res (hcs : FunSupports (↑sc : Set 𝔸) c)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I))
    {D : Finset 𝔸} {t t'' : Tree S.R Y} {w w'' : W} {a : S.Act} {κ'' : S.R a → Tree S.R Y}
    (h : M.ReachesAv D t w t'' w'') (ht'' : t'' = Tree.node a κ'') (hf : M.step a w'' = none) :
    ∀ (e : Tree S.R (Y ⊕ X)) (s : Finset 𝔸), t = res e → M.Good g (sumPost Q I) D e w →
      Supports (↑s : Set 𝔸) e → s ⊆ D → supp g ∪ sQI ∪ sc ⊆ D → False :=
  proof_not_faults_res hcs hQI hc h ht'' hf

/-- 3.8 (a), (M5): iteration under an invariant. -/
theorem Triple.dagger (hE : M.Equivariant)
    (hcs : FunSupports (↑sc : Set 𝔸) c) {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (hQI : Supports (↑sQI : Set 𝔸) (sumPost Q I))
    (hc : ∀ x, M.Triple (c x) {h | (x, h) ∈ I} (sumPost Q I)) (x : X) :
    M.Triple (Tree.dagger c x) {h | (x, h) ∈ I} Q :=
  Triple.proof_dagger hE hcs hQ hQI hc x

end Dagger

end Machine

end SSA
