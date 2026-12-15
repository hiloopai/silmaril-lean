module

public import Silmaril.SSA.Krishnaswami.Par.GhostAlongPeak.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Par.GhostAlongPeak

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Par/GhostAlongPeak.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

section General

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- What a tree that returns shows: it exits with the result at the part returned to, where
moves of the environment beside that part come to; or the environment shows it alone, beside
the part returned to. -/
theorem Returns.show {E : Env 𝔸 W} {h : W} {u : X} :
    ∀ (n : ℕ) {D : Finset 𝔸} {c : Tree S.R X} {h_c : W} {q : E.Q} {ob : AOb 𝔸 W E.Q X},
      M.Returns h u n c h_c → supp h ⊆ D → M.AShow E D c h_c q ob →
      (∃ B N q'', ob = .exit B N u h q'' ∧ E.Moves h D q N q'') ∨ E.Idle h D q ob :=
  Returns.proof_show

namespace FrameRun

variable {g : W} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W} {B : Finset 𝔸} {x : X}

theorem disjoint (r : M.FrameRun g D c h B x h') : Disjoint B D :=
  proof_disjoint r

/-- Fewer names to keep apart from. -/
theorem anti (r : M.FrameRun g D c h B x h') :
    ∀ {D' : Finset 𝔸}, D' ⊆ D → M.FrameRun g D' c h B x h' :=
  @proof_anti 𝔸 _ _ S W _ _ _ M X _ g D c h h' B x r

/-- A step of an action, and a run of the continuation. -/
theorem op_bind {sd : Finset 𝔸} {a : S.Act} {k : S.R a → Tree S.R X}
    (hk : FunSupports (↑sd : Set 𝔸) k) {h₁ h₂ w w' : W} {B₁ B₂ : Finset 𝔸} {y : S.R a} {z : X}
    (hj : Join h g w) (hs : M.Step (Tree.op a) w B₁ (Tree.ret y) w') (hj' : Join h₁ g w')
    (hB : Disjoint B₁ D) (hsd : Disjoint B₁ sd) (r : M.FrameRun g (D ∪ B₁) (k y) h₁ B₂ z h₂) :
    M.FrameRun g D (Tree.bind (Tree.op a) k) h (B₁ ∪ B₂) z h₂ :=
  proof_op_bind hk hj hs hj' hB hsd r

end FrameRun

/-- A run beside one frame, and then moves of the environment: a run that exits. -/
theorem FrameRun.exits {E : Env 𝔸 W} {q : E.Q} {D : Finset 𝔸} {c : Tree S.R X} {h h' : W}
    {B : Finset 𝔸} {x : X} (r : M.FrameRun (E.frame q) D c h B x h') :
    ∀ {N : Finset 𝔸} {q'' : E.Q}, E.Moves h' (D ∪ B) q N q'' →
      M.AExits E D c h q B N x h' q'' :=
  @FrameRun.proof_exits 𝔸 _ _ S W _ _ _ M X _ E q D c h h' B x r

/-- A tree that returns is refined by `ret`. -/
theorem Returns.refNom {c : Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} {n : ℕ}
    (r : M.Returns h u n c h) (hh : supp h ⊆ s) (hu : supp u ⊆ s) :
    M.RefNom s c (Tree.ret u) h :=
  Returns.proof_refNom r hh hu

/-- `ret` is refined by a tree that has, beside every frame, a run that comes back. -/
theorem refNom_ret_of_frameRun {c : Tree S.R X} {u : X} {s : Finset 𝔸} {h : W}
    (hh : supp h ⊆ s) (hu : supp u ⊆ s)
    (H : ∀ g, (∃ w, Join h g w) → ∀ F : Finset 𝔸, ∃ B, M.FrameRun g F c h B u h) :
    M.RefNom s (Tree.ret u) c h :=
  proof_refNom_ret_of_frameRun hh hu H

/-- A step, and then a tree that returns: refined by a step with the same effect. -/
theorem refNom_op_returns (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {a a' : S.Act} {k : S.R a → Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} (hsa : supp a ⊆ s)
    (hh : supp h ⊆ s) (hu : supp u ⊆ s)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      (∃ x', M.Step (Tree.op a') w B (Tree.ret x') w') ∧ ∃ n, M.Returns h' u n (k x) h') :
    M.RefNom s (Tree.bind (Tree.op a) k)
      (Tree.bind (Tree.op a') fun _ => (Tree.ret u : Tree S.R X)) h :=
  proof_refNom_op_returns hI hW hsa hh hu H

/-- A step refines a step with the same effect and then a tree that has, beside the frame of
the step, a run that comes back. -/
theorem refNom_op_frameRun (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {a a' : S.Act}
    {k : S.R a' → Tree S.R X} {u : X} {s : Finset 𝔸} {h : W} (hsa : supp a ⊆ s)
    (hh : supp h ⊆ s) (hu : supp u ⊆ s) (hk : FunSupports (↑s : Set 𝔸) k)
    (H : ∀ g w B x w' h', Join h g w → M.Step (Tree.op a) w B (Tree.ret x) w' → Join h' g w' →
      ∃ x', M.Step (Tree.op a') w B (Tree.ret x') w' ∧
        ∀ F : Finset 𝔸, ∃ B', M.FrameRun g F (k x') h' B' u h') :
    M.RefNom s (Tree.bind (Tree.op a) fun _ => (Tree.ret u : Tree S.R X))
      (Tree.bind (Tree.op a') k) h :=
  proof_refNom_op_frameRun hI hW hsa hh hu hk H

end General

/-! ## The ghost steps -/

section Ghost

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S₀ : ActSig.{u}} {Srt : Type u}
  {El : Srt → Type u} {W : Type u} [∀ s, Nominal 𝔸 (El s)] [NomSepAlg 𝔸 W]
  [∀ k, Nominal 𝔸 (S₀.Arg k)] [∀ k, Nominal 𝔸 (S₀.Ret k)] {M₀ : Machine 𝔸 S₀ W}
  {X : Type u} [Nominal 𝔸 X]

omit [Nominal 𝔸 X] in
/-- An `inhale`, and then an `exhale` of what was inhaled, returns. -/
theorem returns_inhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) {s t : Srt} {𝓟 : Fam 𝔸 (El s) W}
    {𝓠 : El s → Fam 𝔸 (El t) W} (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e)
    (hprec : ∀ y, (𝓠 y).Determinate) (h : W) (u : X) :
    (M₀.withGhostT El).Returns h u 2
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      h :=
  proof_returns_inhale_exhale hW1 hcov hprec h u

/-- The tree of an `exhale` and then `ret u`, as a function of the family. -/
theorem funSupports_exhale_ret {A : Type u} [Nominal 𝔸 A] {t : Srt} {𝓠 : A → Fam 𝔸 (El t) W}
    {n : Finset 𝔸} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) {u : X} (hu : supp u ⊆ n) :
    FunSupports (↑n : Set 𝔸) (fun y : A => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ =>
      (Tree.ret u : Tree (ghostSig 𝔸 S₀ El W).R X)) :=
  proof_funSupports_exhale_ret hQ hu

/-- Beside a frame where something of the family is available, an `inhale` and then an `exhale`
of what was inhaled has a run that comes back. -/
theorem frameRun_inhale_exhale (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W) {s t : Srt}
    {𝓟 : Fam 𝔸 (El s) W} {𝓠 : El s → Fam 𝔸 (El t) W}
    (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e) (hprec : ∀ y, (𝓠 y).Determinate)
    {n : Finset 𝔸} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) {u : X} (hu : supp u ⊆ n) {h g w : W}
    (hj : Join h g w) (hav : ∃ a p, p ∈ 𝓟.sat a ∧ ∃ wp, Join w p wp) (F : Finset 𝔸)
    (hF : n ⊆ F) :
    ∃ B, (M₀.withGhostT El).FrameRun g F
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      h B u h :=
  proof_frameRun_inhale_exhale hW1 hW2 hcov hprec hQ hu hj hav F hF

section Laws

variable (hW1 : NomSepAlg.W1 𝔸 W) (hW2 : NomSepAlg.W2 𝔸 W)

include hW1 hW2

/-- `inhale-exhale` (`equations.md` 4.8), along frames: a part that is inhaled and exhaled at
once was never there.  The family exhaled is the one inhaled, at the value inhaled (`hcov`), and
is precise (`hprec`); beside every frame of the part, something of the family is available
(`hav`). -/
theorem agreeNom_inhale_exhale {s t : Srt} {𝓟 : Fam 𝔸 (El s) W} {𝓠 : El s → Fam 𝔸 (El t) W}
    (hcov : ∀ y p, p ∈ 𝓟.sat y → ∃ e, p ∈ (𝓠 y).sat e) (hprec : ∀ y, (𝓠 y).Determinate)
    {n : Finset 𝔸} {h : W} (hQ : FunSupports (↑n : Set 𝔸) 𝓠) (hh : supp h ⊆ n) {u : X}
    (hu : supp u ⊆ n)
    (hav : ∀ g w, Join h g w → ∃ a p, p ∈ 𝓟.sat a ∧ ∃ wp, Join w p wp) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (inhaleT S₀ s 𝓟) fun y => Tree.bind (exhaleT S₀ t (𝓠 y)) fun _ => Tree.ret u)
      (Tree.ret u) h :=
  proof_agreeNom_inhale_exhale hW1 hW2 hcov hprec hQ hh hu hav

/-- `new-inhale-exhale` (`equations.md` 4.8), along frames.  Something of the family at a name
`l` is available beside the frames that do not have `l`. -/
theorem agreeNom_new_inhale_exhale {s t : Srt} {𝓟 : 𝔸 → Fam 𝔸 (El s) W}
    {𝓠 : 𝔸 → El s → Fam 𝔸 (El t) W}
    (hcov : ∀ l y p, p ∈ (𝓟 l).sat y → ∃ e, p ∈ (𝓠 l y).sat e)
    (hprec : ∀ l y, (𝓠 l y).Determinate) {n : Finset 𝔸} {h : W}
    (hP : FunSupports (↑n : Set 𝔸) 𝓟)
    (hQ : FunSupports (↑n : Set 𝔸) (fun p : 𝔸 × El s => 𝓠 p.1 p.2)) (hh : supp h ⊆ n) {u : X}
    (hu : supp u ⊆ n)
    (hav : ∀ l, l ∉ n → ∀ g w, Join h g w → l ∉ supp w →
      ∃ a p, p ∈ (𝓟 l).sat a ∧ ∃ wp, Join w p wp) :
    (M₀.withGhostT El).AgreeNom n
      (Tree.bind (newT 𝔸 S₀ El W) fun l => Tree.bind (inhaleT S₀ s (𝓟 l)) fun y =>
        Tree.bind (exhaleT S₀ t (𝓠 l y)) fun _ => Tree.ret u)
      (Tree.ret u) h :=
  proof_agreeNom_new_inhale_exhale hW1 hW2 hcov hprec hP hQ hh hu hav

end Laws

end Ghost

end Machine

end SSA
