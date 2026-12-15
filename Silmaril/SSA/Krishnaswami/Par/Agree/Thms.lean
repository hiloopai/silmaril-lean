module

public import Silmaril.SSA.Krishnaswami.Par.Div.Thms
public import Silmaril.SSA.Krishnaswami.Run.Agree.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Agree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Agree.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Agreement beside a local thread (lab-assertions-par.md 6.4)

* `pExits_iff_seq`: the runs of a pool that exit are the runs in which the local thread
  runs to its end and the other thread runs after it.
* `PReaches.inv`, `PReaches.safe`: a pool of two threads with their invariants on separate
  parts keeps them, and no thread of it faults.
* `par_agree`: let `c₁` and `c₁'` have the same `out` from `h₁ · g`, for every frame `g`; this is
  `c₁ ≈ c₁'` on `{h₁}`.  Let both have `PersInv` and let `c₂` have `LocalInv`.  Then the pools
  `c₁ ∥ c₂` and `c₁' ∥ c₂` have the same outcomes and diverge together, from `h₁ · h₂ · u`.

The statement is false for a `c₂` with `PersInv` only: lab-assertions-par.md 6.3 has the
counterexample; it is `InhalePar.par_not_congr` in `Model/InhalePar.lean`.
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- The outcome of two runs in sequence, when the outcome of the second is given by
another representative. -/
theorem _root_.SSA.Nom.Res.mk_pair_congr {B₁ B₁' B₂ F : Finset 𝔸} {x x' : X} {y : Y} {w w' : W}
    (h : Res.mk B₁ (x, w) = Res.mk B₁' (x', w')) (hB : Disjoint B₁ F) (hB' : Disjoint B₁' F)
    (hy : supp y ⊆ F) (hB₂ : B₂ ⊆ F) :
    Res.mk (B₂ ∪ B₁) ((x, y), w) = Res.mk (B₂ ∪ B₁') ((x', y), w') :=
  _root_.SSA.Nom.Res.proof_mk_pair_congr h hB hB' hy hB₂

/-- The runs of a pool that exit: the local thread first. -/
theorem pExits_iff_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} {h₁ h₂ u r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) :
    M.PExits D c₁ c₂ w B x y w' ↔
      ∃ B₂ B₁ w₂, M.ExitsD D c₂ w B₂ y w₂ ∧ M.ExitsD (D ∪ B₂) c₁ w₂ B₁ x w' ∧ B = B₂ ∪ B₁ :=
  ⟨fun h => h.seq hI hW hJ hL hc₁ hc₂ hu hw hs₁ hs₂ hD,
    fun ⟨_, _, _, e₂, e₁, hB⟩ => hB ▸ PExits.of_seq e₂ e₁⟩

/-- A pool keeps the invariants of its threads. -/
theorem PReaches.inv {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸} {c₁ e₁ : Tree S.R X}
    {c₂ e₂ : Tree S.R Y} {w w' : W} (h : M.PReaches D c₁ c₂ w e₁ e₂ w') :
    ∀ {h₁ h₂ u r₁ : W}, J c₁ h₁ → L c₂ h₂ → Join h₂ u r₁ → Join h₁ r₁ w →
      ∃ h₁' h₂' r₁', J e₁ h₁' ∧ L e₂ h₂' ∧ Join h₂' u r₁' ∧ Join h₁' r₁' w' :=
  @PReaches.proof_inv 𝔸 _ _ S W _ _ _ M X Y _ _ J L hJ hL D c₁ e₁ c₂ e₂ w w' h

/-- No thread of a pool faults. -/
theorem PReaches.safe {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop}
    (hJ : M.PersInv J) (hL : M.PersInv L) {D : Finset 𝔸} {c₁ e₁ : Tree S.R X}
    {c₂ e₂ : Tree S.R Y} {w w' : W} (h : M.PReaches D c₁ c₂ w e₁ e₂ w') {h₁ h₂ u r₁ : W}
    (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) :
    (∀ a κ, e₁ = Tree.node a κ → M.step a w' ≠ none) ∧
      (∀ a κ, e₂ = Tree.node a κ → M.step a w' ≠ none) := by
  obtain ⟨h₁', h₂', r₁', he₁, he₂, hu', hw'⟩ := h.inv hJ hL hc₁ hc₂ hu hw
  obtain ⟨r₂, -, hw₂⟩ := join_swap hu' hw'
  exact ⟨fun a κ e => hJ.safe he₁ hw' e, fun a κ e => hL.safe he₂ hw₂ e⟩

/-- One half of `par_agree`, for the runs that exit. -/
theorem PExitsTo.congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (hagree : ∀ g w o, Join h₁ g w → M.ExitsTo c₁ w o → M.ExitsTo c₁' w o)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₂ ∪ supp w ⊆ D)
    {o : Res 𝔸 ((X × Y) × W)} (h : M.PExitsTo D c₁ c₂ w o) : M.PExitsTo D c₁' c₂ w o :=
  PExitsTo.proof_congr hE hI hW hJ hL hagree hc₁ hc₂ hu hw hs₁ hs₂ hD h

/-- Agreement in every fixed frame is kept beside a local thread. -/
theorem par_agree (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J J' : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hJ' : M.PersInv J') (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W}
    (hagree : ∀ g w, Join h₁ g w → M.out c₁ w = M.out c₁' w)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₁' s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₁' : J' c₁' h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₁' : Supports (↑s₁' : Set 𝔸) c₁')
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₁' ∪ s₂ ∪ supp w ⊆ D) :
    (∀ o, M.PExitsTo D c₁ c₂ w o ↔ M.PExitsTo D c₁' c₂ w o) ∧
      (M.PDiv D c₁ c₂ w ↔ M.PDiv D c₁' c₂ w) :=
  proof_par_agree hE hI hW hJ hJ' hL hagree hc₁ hc₁' hc₂ hu hw hs₁ hs₁' hs₂ hD

end Machine

end SSA
