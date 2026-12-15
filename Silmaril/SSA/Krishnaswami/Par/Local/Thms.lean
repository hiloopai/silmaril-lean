module

public import Silmaril.SSA.Krishnaswami.Par.Local.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Local

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Local.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {M}

/-- A local thread is one that may inhale. -/
theorem LocalInv.persInv {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) : M.PersInv L :=
  LocalInv.proof_persInv hL

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- `h₁ · (h₂ · u) = h₂ · (h₁ · u)`. -/
theorem _root_.SSA.SepAlg.join_swap {h₁ h₂ u r₁ w : W} (h1 : Join h₂ u r₁) (h2 : Join h₁ r₁ w) :
    ∃ r₂, Join h₁ u r₂ ∧ Join h₂ r₂ w :=
  _root_.SSA.SepAlg.proof_join_swap h1 h2

/-- A run of a local thread that exits can be taken in any other frame that its names
avoid. -/
theorem LocalInv.exitsD_move {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) {D : Finset 𝔸}
    {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X} (h : M.ExitsD D c w B x w') :
    ∀ {h₀ g g₂ w₂ : W}, L c h₀ → Join h₀ g w → Join h₀ g₂ w₂ → Disjoint B (supp g₂) →
      ∃ h' w₂', Join h' g w' ∧ Join h' g₂ w₂' ∧ M.ExitsD D c w₂ B x w₂' :=
  @LocalInv.proof_exitsD_move 𝔸 _ _ S W _ _ _ M X _ L hL D c w w' B x h

/-- The exits of a pool of a thread that may inhale and a local thread are exits of the
local thread followed by the other. -/
theorem PExits.seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} (h : M.PExits D c₁ c₂ w B x y w') :
    ∀ {h₁ h₂ u r₁ : W} {s₁ s₂ : Finset 𝔸}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      Supports (↑s₁ : Set 𝔸) c₁ → Supports (↑s₂ : Set 𝔸) c₂ → s₁ ∪ s₂ ∪ supp w ⊆ D →
      ∃ B₂ B₁ w₂, M.ExitsD D c₂ w B₂ y w₂ ∧ M.ExitsD (D ∪ B₂) c₁ w₂ B₁ x w' ∧ B = B₂ ∪ B₁ :=
  @PExits.proof_seq 𝔸 _ _ S W _ _ _ M X Y _ _ hI hW J L hJ hL D c₁ c₂ w w' B x y h

end Machine

end SSA
