module

public import Silmaril.SSA.Krishnaswami.Run.Behave.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.BehaveSeq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/BehaveSeq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Behavioural properties: sequencing (lab-assertions-theory.md 4.3)

Let `c : S ⟶ 𝒬`.  `Nb.bind`, `Det.bind`, `Ro.bind`: if `Ψ(S, c)` and `Ψ(𝒬_x, d x)` for every `x`, then
`Ψ(S, c ; d)`.  For `Ψ_nb` the set of `d x` is `D₀ ∪ supp x`.

`OneOut.bind` describes `out(c ; d, w)` when `out(c, w)` and the `out(d x, w')` have one element.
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

section Uniq

variable {c : Tree S.R X} {d : X → Tree S.R Y} {s sd : Finset 𝔸} {w w₁ : W} {B₁ : Finset 𝔸}
  {x : X}

/-- If `c` has the one outcome `νB₁. (x, w₁)`, a run of `c ; d` to a node with `P` passes through
it. -/
theorem halts_bind_uniq (hE : M.Equivariant) {P : S.Act → W → Prop}
    (hP : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w))
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    (h : M.Halts P (Tree.bind c d) w) (hn : ¬ M.Halts P c w) : M.Halts P (d x) w₁ :=
  proof_halts_bind_uniq hE hP hs hd huniq hB₁ h hn

theorem diverges_bind_uniq (hE : M.Equivariant)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    (h : M.Diverges (Tree.bind c d) w) (hn : ¬ M.Diverges c w) : M.Diverges (d x) w₁ :=
  proof_diverges_bind_uniq hE hs hd huniq hB₁ h hn

theorem exits_bind_uniq (hE : M.Equivariant) (hI : M.NoInvent)
    (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (huniq : ∀ o', M.ExitsTo c w o' → o' = Res.mk B₁ (x, w₁)) (hB₁ : Disjoint B₁ sd)
    {B : Finset 𝔸} {y : Y} {w'' : W} (h : M.Exits (Tree.bind c d) w B y w'') :
    ∃ B'' y'' w''', M.Exits (d x) w₁ B'' y'' w''' ∧
      Res.mk B (y, w'') = Res.mk (B₁ ∪ B'') (y'', w''') :=
  proof_exits_bind_uniq hE hI hs hd huniq hB₁ h

end Uniq

/-- `out(c ; d, w)` when `out(c, w)` has one element, and so has `out(d x, w₁)` at its exit. -/
theorem OneOut.bind (hE : M.Equivariant) (hI : M.NoInvent) {c : Tree S.R X}
    {d : X → Tree S.R Y} {s sd D : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hD : sd ⊆ D) {w : W} (hc : M.OneOut c w)
    (hdd : ∀ B₁ x w₁, M.Exits c w B₁ x w₁ → Disjoint B₁ D → M.OneOut (d x) w₁) :
    ¬ M.Faults (Tree.bind c d) w ∧
      ((M.Diverges (Tree.bind c d) w ∧ ∀ o, ¬ M.ExitsTo (Tree.bind c d) w o) ∨
        ∃ B₁ x w₁ B₂ y w₂, M.Exits c w B₁ x w₁ ∧ Disjoint B₁ D ∧ M.Exits (d x) w₁ B₂ y w₂ ∧
          M.ExitsTo (Tree.bind c d) w (Res.mk (B₁ ∪ B₂) (y, w₂)) ∧
          ¬ M.Diverges (Tree.bind c d) w ∧
          ∀ o', M.ExitsTo (Tree.bind c d) w o' → o' = Res.mk (B₁ ∪ B₂) (y, w₂)) :=
  OneOut.proof_bind hE hI hs hd hD hc hdd

variable {c : Tree S.R X} {d : X → Tree S.R Y} {P : Set W} {Q : Set (X × W)}
  {s sd sQ : Finset 𝔸}

/-- 4.3 for `Ψ_det`. -/
theorem Det.bind (hE : M.Equivariant) (hI : M.NoInvent) (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q)
    (hc : M.Det c P) (hdd : ∀ x, M.Det (d x) {h | (x, h) ∈ Q}) : M.Det (Tree.bind c d) P :=
  Det.proof_bind hE hI hs hd hQ hT hc hdd

/-- 4.3 for `Ψ_ro`. -/
theorem Ro.bind (hE : M.Equivariant) (hI : M.NoInvent) (hs : Supports (↑s : Set 𝔸) c)
    (hd : FunSupports (↑sd : Set 𝔸) d) (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q)
    (hc : M.Ro c P) (hdd : ∀ x, M.Ro (d x) {h | (x, h) ∈ Q}) : M.Ro (Tree.bind c d) P :=
  Ro.proof_bind hE hI hs hd hQ hT hc hdd

/-- 4.3 for `Ψ_nb`.  Uses (W1). -/
theorem Nb.bind (hE : M.Equivariant) (hW1 : NomSepAlg.W1 𝔸 W)
    {D₀ : Finset 𝔸} (hs : Supports (↑s : Set 𝔸) c) (hd : FunSupports (↑sd : Set 𝔸) d)
    (hQ : Supports (↑sQ : Set 𝔸) Q) (hT : M.Triple c P Q) (hc : M.Nb D₀ c P)
    (hdd : ∀ x, M.Nb (D₀ ∪ supp x) (d x) {h | (x, h) ∈ Q}) : M.Nb D₀ (Tree.bind c d) P :=
  Nb.proof_bind hE hW1 hs hd hQ hT hc hdd

end Machine

end SSA
