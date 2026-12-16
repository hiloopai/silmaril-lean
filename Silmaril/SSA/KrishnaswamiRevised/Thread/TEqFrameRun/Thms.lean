module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEqFrameRun.Defs
import Silmaril.Proofs.SSA.KrishnaswamiRevised.Thread.TEqFrameRun

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/TEqFrameRun.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}

/-! ## A step of the first segment of a safe tree -/

/-- A step of the first segment of a safe tree, in a frame, keeps the frame, and the tree after is
safe with the part after. -/
theorem SafeDRev.cut_step (hI : M.NoInvent) {D D₁ : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {T T' : Tree S.R (Tree.End 𝔸 Fml S X)} {h g w w' : W} {τ : Tok 𝔸 Fml} {B : Finset 𝔸}
    (hs : M.SafeDRev sem Q Sp D c (h, τ)) (hT : Tree.cut c = T) (hst : M.Step T w B T' w')
    (hj : Join h g w) (hd : Disjoint B D₁) (hD : D ⊆ D₁) (hww : supp w ⊆ D₁)
    (hsup : Supports (↑D₁ : Set 𝔸) T) :
    ∃ (c₁ : Tree (thrSigF 𝔸 Fml S).R X) (h₁ : W), Tree.cut c₁ = T' ∧ Join h₁ g w' ∧
      ∃ D', D' ⊆ D₁ ∪ B ∧ M.SafeDRev sem Q Sp D' c₁ (h₁, τ) :=
  SafeDRev.proof_cut_step hI hs hT hst hj hd hD hww hsup

/-! ## From `h · f` beside `E` to `h` beside `E.plus f` -/

/-- A run of the first segment of a safe tree from `h · f` beside `E`, to an end, is a run from `h`
beside `E.plus f`, to the same end with the part without `f`. -/
theorem SafeDRev.aexits_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} {D₁ : Finset 𝔸}
    {T : Tree S.R (Tree.End 𝔸 Fml S X)} {hf hf' : W} {q q'' : E.Q} {B N : Finset 𝔸}
    {z : Tree.End 𝔸 Fml S X} (e : M.AExits E D₁ T hf q B N z hf' q'') :
    ∀ {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {h : W}, Tree.cut c = T →
      AKnown E D₁ T hf q → D ⊆ D₁ → Join h f hf → M.SafeDRev sem Q Sp D c (h, τ) →
      ∃ h', Join h' f hf' ∧ M.AExits (E.plus f) D₁ T h q B N z h' q'' :=
  @SafeDRev.proof_aexits_unframe 𝔸 _ _ S W _ _ _ Fml _ X _ M sem Q Sp hI hW E _ f τ D₁ T hf hf' q q'' B N z e

/-- The system of the first segment of a safe tree from `h · f` beside `E` is simulated by the one
from `h` beside `E.plus f`: each step, each move with its mark, and `⊥`.  The states of the
environment are the same. -/
theorem asys_unframeRev (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} :
    Sys.Sim (M.asys E) (M.asys (E.plus f))
      (fun (s : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × E.Q)
        (s' : Finset 𝔸 × Tree S.R (Tree.End 𝔸 Fml S X) × W × (E.plus f).Q) =>
        ∃ (D : Finset 𝔸) (c : Tree (thrSigF 𝔸 Fml S).R X) (h : W), Tree.cut c = s.2.1 ∧
          AKnown E s.1 s.2.1 s.2.2.1 s.2.2.2 ∧ D ⊆ s.1 ∧ Join h f s.2.2.1 ∧
          M.SafeDRev sem Q Sp D c (h, τ) ∧ s' = (s.1, s.2.1, h, s.2.2.2)) :=
  proof_asys_unframeRev hI hW

/-- A run of the first segment of a safe tree from `h · f` beside `E` that diverges is one from `h`
beside `E.plus f`. -/
theorem SafeDRev.adiv_unframe (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W}
    [MulAction (FinPerm 𝔸) E.Q] {f : W} {τ : Tok 𝔸 Fml} {D D₁ : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {h hf : W} {q : E.Q}
    (hs : M.SafeDRev sem Q Sp D c (h, τ)) (k : AKnown E D₁ (Tree.cut c) hf q) (hD : D ⊆ D₁)
    (hj : Join h f hf) (hd : M.ADiv E D₁ (Tree.cut c) hf q) :
    M.ADiv (E.plus f) D₁ (Tree.cut c) h q :=
  (asys_unframeRev (sem := sem) (Q := Q) (Sp := Sp) (τ := τ) hI hW).div
    ⟨D, c, h, rfl, k, hD, hj, hs, rfl⟩ hd

/-- One half of the agreement of the first segments of two trees, the first of them safe, at
`h · f`: the ends are related at the part without `f`, and the end of the first tree is safe
there.  What else the first segment shows at `h · f` beside `E`, it shows at `h` beside
`E.plus f`, and there the second has it. -/
theorem RelHalf.cut_frameRev (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeDRev sem Q Sp D c (h, τ))
    (hr : M.RelHalf ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelHalf (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ EndSafeRev M sem Q Sp τ D'' e h') D (Tree.cut c) (Tree.cut c') hf :=
  RelHalf.proof_cut_frameRev hI hW hj hfD hh hs hr

/-- The agreement of the first segments of two safe trees at `h` is an agreement at `h · f`: the
ends are related at the part without `f`, and one of the two ends is safe there. -/
theorem RelNom.cut_frameRev (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {ρ : Finset 𝔸 → Tree.End 𝔸 Fml S X → Tree.End 𝔸 Fml S X → W → Prop} {D : Finset 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {h f hf : W} {τ : Tok 𝔸 Fml} (hj : Join h f hf)
    (hfD : supp f ⊆ D) (hh : supp h ⊆ D) (hs : M.SafeDRev sem Q Sp D c (h, τ))
    (hs' : M.SafeDRev sem Q Sp D c' (h, τ)) (hr : M.RelNom ρ D (Tree.cut c) (Tree.cut c') h) :
    M.RelNom (fun G e e' hf' => ∃ h', Join h' f hf' ∧ ρ G e e' h' ∧ D ⊆ G ∧ supp h' ⊆ G ∧
      ∃ D'', D'' ⊆ G ∧ (EndSafeRev M sem Q Sp τ D'' e h' ∨ EndSafeRev M sem Q Sp τ D'' e' h'))
      D (Tree.cut c) (Tree.cut c') hf :=
  RelNom.proof_cut_frameRev hI hW hj hfD hh hs hs' hr

end Machine

end SSA
