module

public import Silmaril.SSA.Krishnaswami.Par.Div.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.Div

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Div.lean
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

/-- A thread with `PersInv` does not fault, and keeps its invariant. -/
theorem PersInv.reaches {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {c c' : Tree S.R X}
    {w w' : W} (h : M.Reaches c w c' w') :
    ∀ {h₀ g : W}, J c h₀ → Join h₀ g w → ∃ h', Join h' g w' ∧ J c' h' :=
  @PersInv.proof_reaches 𝔸 _ _ S W _ _ _ M X _ J hJ c c' w w' h

theorem PersInv.not_faults {J : Tree S.R X → W → Prop} (hJ : M.PersInv J) {c : Tree S.R X}
    {h₀ g w : W} (hc : J c h₀) (hj : Join h₀ g w) : ¬ M.Faults c w := by
  rintro ⟨c', w', a, κ, hr, rfl, hstep⟩
  obtain ⟨h', hj', hc'⟩ := hJ.reaches hr hc hj
  exact hJ.safe hc' hj' rfl hstep

/-- A run of a local thread that exits leaves the frame alone. -/
theorem LocalInv.exits_frame {L : Tree S.R X → W → Prop} (hL : M.LocalInv L) {c : Tree S.R X}
    {w w' : W} {B : Finset 𝔸} {x : X} (h : M.Exits c w B x w') :
    ∀ {h₀ g : W}, L c h₀ → Join h₀ g w → ∃ h', Join h' g w' :=
  @LocalInv.proof_exits_frame 𝔸 _ _ S W _ _ _ M X _ L hL c w w' B x h

namespace Hist

variable {J : Tree S.R X → W → Prop} {g : W} {E : Finset 𝔸}

theorem mono {E' : Finset 𝔸} {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') (hE : E ⊆ E') : M.Hist J g E' c h N c' h' :=
  proof_mono H hE

theorem supp_part {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') (h0 : supp (𝔸 := 𝔸) h ⊆ E) : supp (𝔸 := 𝔸) h' ⊆ E :=
  proof_supp_part H h0

/-- A history is a run. -/
theorem reaches {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸} (H : M.Hist J g E c h N c' h')
    {w : W} (hj : Join h g w) : ∃ w', Join h' g w' ∧ M.Reaches c w c' w' :=
  proof_reaches H hj

/-- A history can be taken in another frame `g₂`, if every part it owned on the way fits
there and its names avoid `g₂`. -/
theorem move (hJ : M.PersInv J) {c c' : Tree S.R X} {h h' : W} {N : Finset 𝔸}
    (H : M.Hist J g E c h N c' h') {g₂ : W}
    (fits : ∀ x : W, supp (𝔸 := 𝔸) x ⊆ E → (∃ y, Join x g y) → ∃ y, Join x g₂ y)
    (h0 : supp (𝔸 := 𝔸) h ⊆ E) (hN : Disjoint N (supp g₂)) : M.Hist J g₂ E c h N c' h' :=
  proof_move hJ H fits h0 hN

end Hist

variable (M)

variable {M}

namespace CongrInv

variable {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} {c₁ : Tree S.R X} {h₁ u : W}
  {Dt : Finset 𝔸} {e₂ : Tree S.R Y} {v h₂ r₁ : W} {s₂ Do : Finset 𝔸} {ci : Tree S.R X}
  {hi w : W} {N si : Finset 𝔸}

/-- A step of the first thread keeps the invariant. -/
theorem left (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si) {B : Finset 𝔸}
    {ci' : Tree S.R X} {w' : W} (hs : M.Step ci w B ci' w') (hd : Disjoint B Do)
    (hp' : M.PDiv (Do ∪ B) ci' e₂ w') :
    ∃ hi', M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ (Do ∪ B) ci' hi' w' (N ∪ B)
      (si ∪ supp w ∪ B) :=
  proof_left hI hW hJ k hs hd hp'

/-- A step of the second thread is a step beside a first thread that has not started, and
keeps the invariant: the steps that the first thread took can be taken after it. -/
theorem right (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J) (hL : M.LocalInv L)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si) {B : Finset 𝔸}
    {e₂' : Tree S.R Y} {w' : W} (hs : M.Step e₂ w B e₂' w') (hd : Disjoint B Do)
    (hp' : M.PDiv (Do ∪ B) ci e₂' w') :
    ∃ v' h₂' r₁', M.Step e₂ v B e₂' v' ∧ Disjoint B Dt ∧
      M.CongrInv J L c₁ h₁ u (Dt ∪ B) e₂' v' h₂' r₁' (s₂ ∪ supp v ∪ B) (Do ∪ B) ci hi w' N
        si :=
  proof_right hI hW hJ hL k hs hd hp'

/-- If the second thread takes no step in the rest of the given run, the first thread
diverges beside it, and so it does from its start, in the frame that the second thread has
reached. -/
theorem stops (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) (hJ : M.PersInv J)
    (k : M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si)
    (hb : ¬ ∃ (Do : Finset 𝔸) (ci : Tree S.R X) (hi w : W) (N si B : Finset 𝔸)
      (e₂' : Tree S.R Y) (w' : W), M.CongrInv J L c₁ h₁ u Dt e₂ v h₂ r₁ s₂ Do ci hi w N si ∧
        M.Step e₂ w B e₂' w' ∧ Disjoint B Do ∧ M.PDiv (Do ∪ B) ci e₂' w')
    (hbot : e₂ ≠ ⊥) : M.Diverges c₁ v :=
  proof_stops hI hW hJ k hb hbot

end CongrInv

/-- A pool that diverges, of a thread `c₁` that may inhale and a local thread `c₂`.  Either `c₂`
diverges beside `c₁`, which has not started; or `c₂` runs for a while beside it, and from the
state it reaches `c₁` diverges. -/
theorem PDiv.split (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ : Tree S.R X} {h₁ u : W} {D : Finset 𝔸} {c₂ : Tree S.R Y}
    {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁)
    (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁) (hs₂ : Supports (↑s₂ : Set 𝔸) c₂)
    (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.DivD D c₂ w ∨ ∃ (B : Finset 𝔸) (e₂ : Tree S.R Y) (v h₂' r₁' : W) (s₂' : Finset 𝔸),
      M.ReachesD D c₂ w B e₂ v ∧ L e₂ h₂' ∧ Join h₂' u r₁' ∧ Join h₁ r₁' v ∧ M.Diverges c₁ v ∧
        Supports (↑s₂' : Set 𝔸) e₂ ∧ s₂' ⊆ D ∪ B ∧ supp v ⊆ D ∪ B :=
  PDiv.proof_split hI hW hJ hL hc₁ hc₂ hu hw hs₁ hs₂ hD hdiv

/-- If the pool of `c₁` and `c₂` diverges, so does the pool of `c₁'` and `c₂`, when `c₁'` diverges
wherever `c₁` does. -/
theorem PDiv.congr (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {c₁ c₁' : Tree S.R X} {h₁ u : W} {s₁' : Finset 𝔸}
    (hs₁' : Supports (↑s₁' : Set 𝔸) c₁')
    (hagree : ∀ g w, Join h₁ g w → M.Diverges c₁ w → M.Diverges c₁' w)
    {D : Finset 𝔸} {c₂ : Tree S.R Y} {w h₂ r₁ : W} {s₁ s₂ : Finset 𝔸} (hc₁ : J c₁ h₁)
    (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (hs₁ : Supports (↑s₁ : Set 𝔸) c₁)
    (hs₂ : Supports (↑s₂ : Set 𝔸) c₂) (hD : s₁ ∪ s₂ ∪ supp w ⊆ D) (hdiv : M.PDiv D c₁ c₂ w) :
    M.PDiv D c₁' c₂ w :=
  PDiv.proof_congr hE hI hW hJ hL hs₁' hagree hc₁ hc₂ hu hw hs₁ hs₂ hD hdiv

end Machine

end SSA
