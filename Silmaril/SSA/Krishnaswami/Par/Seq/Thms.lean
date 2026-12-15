module

public import Silmaril.SSA.Krishnaswami.Par.Interleave.Thms
public import Silmaril.SSA.Krishnaswami.Par.Agree.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Par.Seq

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/Seq.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The sequential image of an interleaving (lab-assertions-par.md 10.3 (e))

* `ExitsD.bind`, `ExitsD.of_bind`: sequencing, for runs whose names are apart.
* `DivD.bind_left`, `DivD.bind_right`, `DivD.of_bind`: the same for runs that diverge.
* `Sched.exitsD_inter_seq`, `Sched.exitsTo_inter_seq`: beside a local thread `c₂`, the runs of
  `c₁ ∥ c₂` that exit are the runs of `c₂ ; (y ↦ c₁ ; (x ↦ ret (x, y)))` that exit.  So `c₁ ∥ c₂` has the
  outcomes of its sequential image.

Not here: the same for divergence, which needs that the local thread is not blocked
(lab-assertions-par.md 7.4 (b)).
-/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

/-- A run of `c` and then a run of `d x`, with names apart, is a run of `c ; d`. -/
theorem ExitsD.bind {d : X → Tree S.R Y} {D : Finset 𝔸} {c : Tree S.R X} {w w' : W}
    {B : Finset 𝔸} {x : X} (h : M.ExitsD D c w B x w') :
    FunSupports (↑D : Set 𝔸) d → ∀ {B' : Finset 𝔸} {y : Y} {w'' : W},
      M.ExitsD (D ∪ B) (d x) w' B' y w'' → M.ExitsD D (Tree.bind c d) w (B ∪ B') y w'' :=
  ExitsD.proof_bind h

/-- A run of `c ; d`, with names apart, is a run of `c` and then a run of `d x`. -/
theorem ExitsD.of_bind (hI : M.NoInvent) {d : X → Tree S.R Y} {D : Finset 𝔸} {e : Tree S.R Y}
    {w w'' : W} {B : Finset 𝔸} {y : Y} (h : M.ExitsD D e w B y w'') :
    ∀ c : Tree S.R X, e = Tree.bind c d → Supports (↑D : Set 𝔸) c → supp w ⊆ D →
      ∃ B₁ x w' B₂, M.ExitsD D c w B₁ x w' ∧ M.ExitsD (D ∪ B₁) (d x) w' B₂ y w'' ∧
        B = B₁ ∪ B₂ :=
  ExitsD.proof_of_bind hI h

/-- A run of `c` that diverges, with names apart, is a run of `c ; d` that diverges. -/
theorem DivD.bind_left {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {D : Finset 𝔸} {c : Tree S.R X} {w : W} (h : M.DivD D c w) (hD : sd ⊆ D) :
    M.DivD D (Tree.bind c d) w :=
  DivD.proof_bind_left hd h hD

/-- A run of `c` that exits and then a run of `d x` that diverges, with names apart, is a run
of `c ; d` that diverges. -/
theorem DivD.bind_right {sd : Finset 𝔸} {d : X → Tree S.R Y} (hd : FunSupports (↑sd : Set 𝔸) d)
    {D : Finset 𝔸} {c : Tree S.R X} {w w' : W} {B : Finset 𝔸} {x : X}
    (h : M.ExitsD D c w B x w') :
    sd ⊆ D → M.DivD (D ∪ B) (d x) w' → M.DivD D (Tree.bind c d) w :=
  DivD.proof_bind_right hd h

/-- A run of `c ; d` that diverges, with names apart: `c` diverges, or `c` exits and `d x`
diverges. -/
theorem DivD.of_bind (hI : M.NoInvent) {d : X → Tree S.R Y} {D : Finset 𝔸} {c : Tree S.R X}
    {w : W} (h : M.DivD D (Tree.bind c d) w) (hs : Supports (↑D : Set 𝔸) c) (hw : supp w ⊆ D) :
    M.DivD D c w ∨ ∃ B₁ x w', M.ExitsD D c w B₁ x w' ∧ M.DivD (D ∪ B₁) (d x) w' :=
  DivD.proof_of_bind hI h hs hw

namespace Sched

variable (𝒮 : M.Sched)

/-- Beside a local thread, the runs of an interleaving that exit are the runs of its
sequential image. -/
theorem exitsD_inter_seq (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w w' : W}
    {B : Finset 𝔸} {x : X} {y : Y} {h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂)
    (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w) (g : Known D c₁ c₂ w) :
    M.ExitsD D (𝒮.inter c₁ c₂) w B (x, y) w' ↔
      M.ExitsD D (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w B (x, y) w' :=
  proof_exitsD_inter_seq 𝒮 hI hW hJ hL hc₁ hc₂ hu hw g

/-- Beside a local thread, an interleaving has the outcomes of its sequential image. -/
theorem exitsTo_inter_seq (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {J : Tree S.R X → W → Prop} {L : Tree S.R Y → W → Prop} (hJ : M.PersInv J)
    (hL : M.LocalInv L) {D : Finset 𝔸} {c₁ : Tree S.R X} {c₂ : Tree S.R Y} {w : W}
    {h₁ h₂ u r₁ : W} (hc₁ : J c₁ h₁) (hc₂ : L c₂ h₂) (hu : Join h₂ u r₁) (hw : Join h₁ r₁ w)
    (g : Known D c₁ c₂ w) (o : Res 𝔸 ((X × Y) × W)) :
    M.ExitsTo (𝒮.inter c₁ c₂) w o ↔
      M.ExitsTo (c₂.bind fun y => c₁.bind fun x => Tree.ret (x, y)) w o :=
  proof_exitsTo_inter_seq 𝒮 hE hI hW hJ hL hc₁ hc₂ hu hw g o

end Sched

end Machine

end SSA
