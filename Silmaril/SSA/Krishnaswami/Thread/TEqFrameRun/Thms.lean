module

public import Silmaril.SSA.Krishnaswami.Thread.TEqFrameRun.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.TEqFrameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrameRun.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

section Plus

variable {E : Env 𝔸 W} {f g h hf w : W}

open Classical in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.plus_frame {q : E.Q} (hg : Join f (E.frame q) g) : (E.plus f).frame q = g :=
  Env.proof_plus_frame hg

open Classical in
omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem Env.plus_frame_none {q : E.Q} (hex : ¬ ∃ w, Join f (E.frame q) w) :
    (E.plus f).frame q = emp :=
  Env.proof_plus_frame_none hex

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- `h · (f · g)` is `(h · f) · g`. -/
theorem plus_out {fr : W} (hg : Join f fr g) (hw : Join h g w) :
    ∃ y, Join h f y ∧ Join y fr w :=
  proof_plus_out hg hw

theorem Env.Named.plus [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)
    (hfG : supp f ⊆ G) : (E.plus f).Named G :=
  Env.Named.proof_plus hN hfG

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- If `h · f` fits a state of `E`, then `h` fits it in `E.plus f`, and `f` composes with its
frame. -/
theorem Env.fits_plus {q : E.Q} (hj : Join h f hf) (hfit : E.Fits hf q) :
    (E.plus f).Fits h q ∧ ∃ g, Join f (E.frame q) g :=
  Env.proof_fits_plus hj hfit

end Plus

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## A step of the first segment of a safe tree -/

/-- A step of the first segment of a safe tree, in a frame, keeps the frame, and the tree after is
safe with the part after. -/
theorem SafeD.cut_step (hI : M.NoInvent) {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {h g w w' : W} {τ : Tok 𝔸 Fml} {B : Finset 𝔸}
    (hs : M.SafeD sem Q Sp D c (h, τ)) (hT : Tree.cut c = T) (hst : M.Step T w B T' w')
    (hj : Join h g w) (hd : Disjoint B D₁) (hD : D ⊆ D₁) (hww : supp w ⊆ D₁)
    (hsup : Supports (↑D₁ : Set 𝔸) T) :
    ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W), Tree.cut c₁ = T' ∧ Join h₁ g w' ∧
      ∃ D', D' ⊆ D₁ ∪ B ∧ M.SafeD sem Q Sp D' c₁ (h₁, τ) :=
  SafeD.proof_cut_step hI hs hT hst hj hd hD hww hsup

/-! ## From `h · f` beside `E` to `h` beside `E.plus f` -/

/-- A run of the first segment of a safe tree from `h · f` beside `E`, to an end, is a run from `h`
beside `E.plus f`, to the same end with the part without `f`. -/
theorem SafeD.aexits_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} {D₁ : Finset 𝔸}
    {T : Tree S.R (Tree.End 𝔸 Fml S X)} {hf hf' : W} {q q'' : E.Q} {B N : Finset 𝔸}
    {z : Tree.End 𝔸 Fml S X} (e : M.AExits E D₁ T hf q B N z hf' q'') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T →
      AKnown E D₁ T hf q → D ⊆ D₁ → Join h f hf → M.SafeD sem Q Sp D c (h, τ) →
      ∃ h', Join h' f hf' ∧ M.AExits (E.plus f) D₁ T h q B N z h' q'' :=
  @SafeD.proof_aexits_unframe 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI hW E _ f τ D₁ T hf hf' q q'' B N z e

/-- The system of the first segment of a safe tree from `h · f` beside `E` is simulated by the one
from `h` beside `E.plus f`: each step, each move with its mark, and `⊥`.  The states of the
environment are the same. -/
theorem asys_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} :
    Sys.Sim (M.asys E) (M.asys (E.plus f))
      (fun (s : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × E.Q)
        (s' : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (E.plus f).Q) =>
        ∃ (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), Tree.cut c = s.2.1 ∧
          AKnown E s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ D ⊆ s.1 ∧ Join h f s.2.2.1 ∧
          M.SafeD sem Q Sp D c (h, τ) ∧ s' = (s.1, s.2.1, h, s.2.2.2)) :=
  proof_asys_unframe hI hW

/-- A run of the first segment of a safe tree from `h · f` beside `E` that diverges is one from `h`
beside `E.plus f`. -/
theorem SafeD.adiv_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {h hf : W} {q : E.Q}
    (hs : M.SafeD sem Q Sp D c (h, τ)) (k : AKnown E D₁ (Tree.cut c) hf q) (hD : D ⊆ D₁)
    (hj : Join h f hf) (hd : M.ADiv E D₁ (Tree.cut c) hf q) :
    M.ADiv (E.plus f) D₁ (Tree.cut c) h q :=
  (asys_unframe (sem := sem) (Q := Q) (Sp := Sp) (τ := τ) hI hW).div
    ⟨D, c, h, rfl, k, hD, hj, hs, rfl⟩ hd

/-! ## From `h` beside `E.plus f` to `h · f` beside `E` -/

section Back

variable {Z : Type u} [Nominal 𝔸 Z]

/-- A run from `h` beside `E.plus f`, to an exit, is a run from `h · f` beside `E`, to the same exit
with `f` in the part. -/
theorem AExits.plus_frame (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W} {f : W} {D : Finset 𝔸}
    {T : Tree S.R Z} {h h' : W} {q q'' : (E.plus f).Q} {B N : Finset 𝔸} {x : Z}
    (e : M.AExits (E.plus f) D T h q B N x h' q'') :
    ∀ {hf : W}, Join h f hf → (∃ g, Join f (E.frame q) g) → supp f ⊆ D →
      ∃ hf', Join h' f hf' ∧ M.AExits E D T hf q B N x hf' q'' :=
  @AExits.proof_plus_frame 𝔸 _ _ S W _ _ _ M Z _ hW E f D T h h' q q'' B N x e

/-- The system of a tree from `h` beside `E.plus f` is simulated by the one from `h · f` beside
`E`: each step, each move with its mark, and `⊥`.  The states of the environment are the same. -/
theorem asys_plus_frame (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W} {f : W} :
    Sys.Sim (M.asys (E.plus f)) (M.asys E)
      (fun (s : Finset 𝔸 × Tree S.R Z × W × (E.plus f).Q)
        (s' : Finset 𝔸 × Tree S.R Z × W × E.Q) =>
        ∃ hf : W, Join s.2.2.1 f hf ∧ (∃ g, Join f (E.frame s.2.2.2) g) ∧ supp f ⊆ s.1 ∧
          s' = (s.1, s.2.1, hf, s.2.2.2)) :=
  proof_asys_plus_frame hW

/-- A run from `h` beside `E.plus f` that diverges is one from `h · f` beside `E`. -/
theorem ADiv.plus_frame (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W} {f : W} {D : Finset 𝔸}
    {T : Tree S.R Z} {h hf : W} {q : (E.plus f).Q} (hj : Join h f hf)
    (hdef : ∃ g, Join f (E.frame q) g) (hfD : supp f ⊆ D) (hd : M.ADiv (E.plus f) D T h q) :
    M.ADiv E D T hf q :=
  (asys_plus_frame hW).div ⟨hf, hj, hdef, hfD, rfl⟩ hd

end Back

/-- One half of the agreement of the first segments of two trees, the first of them safe, at
`h · f`: the ends are related at the part without `f`, and the end of the first tree is safe
there.  What else the first segment shows at `h · f` beside `E`, it shows at `h` beside
`E.plus f`, and there the second has it. -/
theorem RelHalf.cut_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeD sem Q Sp D c (h, τ))
    (hr : M.RelHalf ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelHalf (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ EndSafe M sem Q Sp τ D'' e h') D (Tree.cut c) (Tree.cut c') hf :=
  RelHalf.proof_cut_frame hI hW hj hfD hh hs hr

/-- The agreement of the first segments of two safe trees at `h` is an agreement at `h · f`: the
ends are related at the part without `f`, and one of the two ends is safe there. -/
theorem RelNom.cut_frame (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeD sem Q Sp D c (h, τ))
    (hs' : M.SafeD sem Q Sp D c' (h, τ)) (hr : M.RelNom ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelNom (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ (EndSafe M sem Q Sp τ D'' e h' ∨ EndSafe M sem Q Sp τ D'' e' h'))
      D (Tree.cut c) (Tree.cut c') hf :=
  RelNom.proof_cut_frame hI hW hj hfD hh hs hs' hr

end Machine

end SSA
