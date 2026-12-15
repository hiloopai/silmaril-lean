module

public import Silmaril.SSA.Krishnaswami.Run.Frame.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Dagger.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Iter.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Iteration under an invariant (lab-assertions-theory.md 3.8 (a), (M5))

`Triple.dagger`: if `c x : 𝓘_x ⟶ 𝒬 + 𝓘` for every `x`, then `c† x : 𝓘_x ⟶ 𝒬` for every `x`.

The proof follows a run of `c† x`.  Each tree on it is `e ; [ret, c†]` for a tree `e` that is what
remains of one round of the body, and `e` is *good* from the current state: it does not fault,
and its exits are in `𝒬 + 𝓘` with the frame untouched.  A round that performs no action leaves
no step on the run; `Tree.dagger_ne_bot` deals with those.

Not here: 3.8 (b), (c) and (d).
-/

@[expose] public section

universe u

namespace SSA

open Nom

open scoped Pointwise

/-- `𝒬 + 𝓘`, a postcondition on `Y + X`. -/
def sumPost {X Y W : Type*} (Q : Set (Y × W)) (I : Set (X × W)) : Set ((Y ⊕ X) × W) :=
  {p | Sum.elim (fun y => (y, p.2) ∈ Q) (fun x => (x, p.2) ∈ I) p.1}

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y Z : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- `e` is good from `w`, for the frame `g`: it does not fault, and a run that exits with names
off `D` exits in `𝒬`, with the frame untouched. -/
def Good (g : W) (Q : Set (Z × W)) (D : Finset 𝔸) (e : Tree S.R Z) (w : W) : Prop :=
  ¬ M.Faults e w ∧ ∀ B z w₁, M.Exits e w B z w₁ → Disjoint B D →
    ∃ h₁, SepAlg.Join h₁ g w₁ ∧ (z, h₁) ∈ Q

variable {M}

theorem Good.mono {g : W} {Q : Set (Z × W)} {D D' : Finset 𝔸} {e : Tree S.R Z} {w : W}
    (h : M.Good g Q D e w) (hD : D ⊆ D') : M.Good g Q D' e w :=
  ⟨h.1, fun B z w₁ hex hdis => h.2 B z w₁ hex (hdis.mono_right hD)⟩

theorem Good.step {g : W} {Q : Set (Z × W)} {D : Finset 𝔸} {e e₁ : Tree S.R Z} {w w₁ : W}
    {B : Finset 𝔸} (h : M.Good g Q D e w) (hs : M.Step e w B e₁ w₁) (hB : Disjoint B D) :
    M.Good g Q D e₁ w₁ :=
  ⟨fun hf => h.1 (Halts.step hs hf), fun _ z w₂ hex hdis =>
    h.2 _ z w₂ (Exits.step hs hex) (Finset.disjoint_union_left.2 ⟨hB, hdis⟩)⟩

theorem Triple.good {e : Tree S.R Z} {P : Set W} {Q : Set (Z × W)} (hT : M.Triple e P Q)
    {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q) {h g w : W} (hh : h ∈ P)
    (hj : SepAlg.Join h g w) {D : Finset 𝔸} (hD : supp g ∪ sQ ⊆ D) : M.Good g Q D e w :=
  ⟨(hT h hh g w hj).1, fun _ _ _ hex hdis => hT.exits hQ hh hj hex (hdis.mono_right hD)⟩

end Machine

end SSA
