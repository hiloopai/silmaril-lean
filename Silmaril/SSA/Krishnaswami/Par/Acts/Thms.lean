module

public import Silmaril.SSA.Krishnaswami.Par.Acts.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Acts

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Acts.lean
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

theorem LocalAct.persAct {a : S.Act} (ha : M.LocalAct a) : M.PersAct a :=
  LocalAct.proof_persAct ha

theorem Acts.node {𝒜 : S.Act → Prop} {a : S.Act} {κ : S.R a → Tree S.R X}
    (h : Acts 𝒜 (Tree.node a κ)) : 𝒜 a ∧ ∀ r, Acts 𝒜 (κ r) :=
  Acts.proof_node h

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Acts.mono {𝒜 𝒜' : S.Act → Prop} (h𝒜 : ∀ a, 𝒜 a → 𝒜' a) {c : Tree S.R X}
    (h : Acts 𝒜 c) : Acts 𝒜' c := by
  obtain ⟨I, hI, hstep⟩ := h
  exact ⟨I, hI, fun c a κ hc e => ⟨h𝒜 a (hstep c a κ hc e).1, (hstep c a κ hc e).2⟩⟩

/-- The unit has no name. -/
theorem _root_.SSA.NomSepAlg.supp_emp : supp (𝔸 := 𝔸) (SepAlg.emp : W) = ∅ :=
  _root_.SSA.NomSepAlg.proof_supp_emp

/-- A step in the frame `g` is a step in the frame `g₂`, if its result is defined there. -/
theorem PersAct.step_move (hW : NomSepAlg.W1 𝔸 W) {a : S.Act} {κ : S.R a → Tree S.R X}
    (ha : M.PersAct a) {h g w w' h' g₂ w₂ w₂' : W} {B : Finset 𝔸} {c' : Tree S.R X}
    (h0 : M.step a h ≠ none) (hj : Join h g w) (hs : M.Step (Tree.node a κ) w B c' w')
    (hj' : Join h' g w') (hj₂ : Join h g₂ w₂) (hj₂' : Join h' g₂ w₂')
    (hd : Disjoint B (supp g₂)) : M.Step (Tree.node a κ) w₂ B c' w₂' :=
  PersAct.proof_step_move hW ha h0 hj hs hj' hj₂ hj₂' hd

/-- The invariant of a tree whose actions may inhale: it does not fault from its part
alone. -/
theorem persInv_acts (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.PersAct a) :
    M.PersInv (fun (c : Tree S.R X) (h : W) => Acts 𝒜 c ∧ ¬ M.Faults c h) :=
  proof_persInv_acts hW h𝒜

/-- The invariant of a tree whose actions are local. -/
theorem localInv_acts (hW : NomSepAlg.W1 𝔸 W) {𝒜 : S.Act → Prop}
    (h𝒜 : ∀ a, 𝒜 a → M.LocalAct a) :
    M.LocalInv (fun (c : Tree S.R X) (h : W) => Acts 𝒜 c ∧ ¬ M.Faults c h) :=
  proof_localInv_acts hW h𝒜

end Machine

end SSA
