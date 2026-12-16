module

public import Silmaril.SSA.ExecutionComparison.Defs

public section

namespace SSA.ExecutionComparison.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

theorem simulate {Z : Type u} [Nominal 𝔸 Z] (he : M.Equivariant) (hi : M.NoInvent)
    {c : X → Tree S.R (Y ⊕ X)} {d : Z → Tree S.R (Y ⊕ Z)} {m : X → Tree S.R Z}
    {Q : Set (Y × W)} {I : Set (X × W)} {J : Set (Z × W)} {F : Finset 𝔸}
    (cs : FunSupports (↑F : Set 𝔸) c) (ds : FunSupports (↑F : Set 𝔸) d)
    (ms : FunSupports (↑F : Set 𝔸) m) (qs : Supports (↑F : Set 𝔸) Q)
    (isup : Supports (↑F : Set 𝔸) I) (js : Supports (↑F : Set 𝔸) J)
    (hc : ∀ x, M.Triple (c x) {h | (x,h) ∈ I} (sumPost Q I))
    (hd : ∀ z, M.Triple (d z) {h | (z,h) ∈ J} (sumPost Q J))
    (hm : ∀ x, M.TripleTotal (m x) {h | (x,h) ∈ I} J)
    (square : ∀ x, M.Agree ((c x).bind (hat m)) ((m x).bind d) {h | (x,h) ∈ I})
    (repair : ∀ g, (∀ x w, M.SimGood I g x w → M.OneOut (m x) w) ∨
      ((∀ x w, M.SimGood I g x w → M.OneOut (c x) w) ∧
       (∀ z w, M.SimGood J g z w → M.Diverges (d z) w ∨ ∃ o, M.ExitsTo (d z) w o)))
    (x : X) : M.Agree (Tree.dagger c x) ((m x).bind (Tree.dagger d)) {h | (x,h) ∈ I} := by
  intro h hh g w j
  let D := F ∪ supp x ∪ supp g
  have sub : (↑F : Set 𝔸) ⊆ ↑D := fun _ ha => Finset.mem_union_left _ (Finset.mem_union_left _ ha)
  have Qs : Supports (↑D : Set 𝔸) Q := fun π hp => qs π (fun a ha => hp a (sub ha))
  have Is : Supports (↑D : Set 𝔸) I := fun π hp => isup π (fun a ha => hp a (sub ha))
  have Js : Supports (↑D : Set 𝔸) J := fun π hp => js π (fun a ha => hp a (sub ha))
  have H : M.SimHyp c d m Q I J g D :=
    ⟨he, hi, cs.mono sub, ds.mono sub, ms.mono sub, Finset.subset_union_right,
     by simpa only [Finset.union_self] using supports_sumPost Qs Is,
     by simpa only [Finset.union_self] using supports_sumPost Qs Js, Is, Js, hc, hd, hm, square⟩
  refine H.out_eq Qs ?_ (Finset.subset_union_right.trans Finset.subset_union_left) hh j
  rcases repair g with h | ⟨h,k⟩
  · exact H.stepT_fun h
  · exact H.stepT_det h k

end SSA.ExecutionComparison.Proofs
