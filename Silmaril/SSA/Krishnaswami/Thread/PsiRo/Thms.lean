module

public import Silmaril.SSA.Krishnaswami.Thread.PsiRo.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PsiRo

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PsiRo.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

variable {M : Machine 𝔸 S W} {X Y Z Z' : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  [Nominal 𝔸 Z']

/-- The exit of a tree that agrees with `ret x`, from the part `h` in the frame `g`, is an end of
the segment at `h`: the run that reaches it leaves the state, and so the part. -/
theorem AgreeNom.segEnd (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {s D : Finset 𝔸} {c : Tree S.R Z} {x : Z} {h g w : W} (hs : Supports (↑D : Set 𝔸) c)
    (hnf : ¬ M.Faults c h) (hj : Join h g w) (hag : M.AgreeNom s c (Tree.ret x) w) :
    ∃ D', M.SegEnd D c h D' x h :=
  AgreeNom.proof_segEnd hE hW hP hs hnf hj hag

/-! ## The laws -/

theorem psiRo_safe {D : Finset 𝔸} {c : Tree S.R Z} {h : W} (hΨ : M.psiRo Z D c h) :
    ¬ M.Faults c h :=
  proof_psiRo_safe hΨ

theorem psiRo_ret (D : Finset 𝔸) (z : Z) (h : W) : M.psiRo Z D (Tree.ret z) h :=
  proof_psiRo_ret D z h

theorem psiRo_frame {D : Finset 𝔸} {c : Tree S.R Z} {h g w : W} (hΨ : M.psiRo Z D c h)
    (hj : Join h g w) : M.psiRo Z D c w :=
  proof_psiRo_frame hΨ hj

/-- `Ψ_ro` is carried by every permutation. -/
theorem psiRo_smul (hE : M.Equivariant) (π : FinPerm 𝔸) {D : Finset 𝔸} {c : Tree S.R Z} {h : W}
    (hΨ : M.psiRo Z D c h) : M.psiRo Z (D.map π.toEmbedding) (π • c) (π • h) :=
  proof_psiRo_smul hE π hΨ

/-- `;` keeps `Ψ_ro`.  If the first tree agrees with `⊥`, so does the sequence.  If it agrees with
`ret x`, its exit `x` is an end, at the part, and the sequence agrees with the second tree
there. -/
theorem psiRo_bind (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {D : Finset 𝔸} {c : Tree S.R Z} {k : Z → Tree S.R Z'} {h : W}
    (hc : Supports (↑D : Set 𝔸) c) (hk : FunSupports (↑D : Set 𝔸) k) (hΨ : M.psiRo Z D c h)
    (hend : ∀ D' z h', M.SegEnd D c h D' z h' → M.psiRo Z' D' (k z) h') :
    M.psiRo Z' D (Tree.bind c k) h :=
  proof_psiRo_bind hE hI hW hP hc hk hΨ hend

section Loop

variable {f : X → Tree S.R (Y ⊕ X)} {s : Finset 𝔸} {w : W}

theorem roBody_ret {x : X} {r : Y ⊕ X} (hr : M.AgreeNom (s ∪ supp x) (f x) (Tree.ret r) w) :
    M.roBody f s w x = Tree.ret r :=
  proof_roBody_ret hr

theorem roBody_bot {x : X} (hb : M.AgreeNom (s ∪ supp x) (f x) ⊥ w) : M.roBody f s w x = ⊥ :=
  proof_roBody_bot hb

theorem roBody_cases (x : X) : M.roBody f s w x = ⊥ ∨ ∃ z, M.roBody f s w x = Tree.ret z :=
  proof_roBody_cases x

/-- The rounds of `roBody` are carried by the permutations that fix the names of the loop and
of the state: the `ret` that a round agrees with is fixed by the round. -/
theorem roBody_funSupports (hE : M.Equivariant) (hf : FunSupports (↑s : Set 𝔸) f)
    (hw : supp w ⊆ s) : FunSupports (↑s : Set 𝔸) (M.roBody f s w) :=
  proof_roBody_funSupports hE hf hw

/-- A loop whose rounds are `⊥` or `ret` is `⊥` or `ret`. -/
theorem dagger_bot_or_ret {f' : X → Tree S.R (Y ⊕ X)}
    (hf' : ∀ x, f' x = ⊥ ∨ ∃ z, f' x = Tree.ret z) (x : X) :
    Tree.dagger f' x = ⊥ ∨ ∃ y, Tree.dagger f' x = Tree.ret y :=
  proof_dagger_bot_or_ret hf' x

end Loop

/-- Loops keep `Ψ_ro`.  Each round from a state of the invariant agrees with `⊥` or with one
`ret`, at the one state `w`; its exit to the loop is an end, at the part, and so in the
invariant.  The loop agrees with the loop of these `ret`s and `⊥`s. -/
theorem psiRo_dagger (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) {f : X → Tree S.R (Y ⊕ X)} {I : Finset 𝔸 → X → W → Prop}
    {D₀ : Finset 𝔸} (hf : FunSupports (↑D₀ : Set 𝔸) f)
    (H : ∀ D x h, D₀ ⊆ D → I D x h → Supports (↑D : Set 𝔸) (f x) ∧ M.psiRo (Y ⊕ X) D (f x) h ∧
      ∀ D' x' h', M.SegEnd D (f x) h D' (Sum.inr x') h' → I D' x' h') :
    ∀ D x h, D₀ ⊆ D → I D x h → M.psiRo Y D (Tree.dagger f x) h :=
  proof_psiRo_dagger hE hI hW hP hf H

/-- `Ψ_ro` has the laws of a predicate on segments. -/
theorem segLaws_ro (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    (hP : ∀ a, M.PersAct a) : M.SegLaws (psiRo M) :=
  proof_segLaws_ro hE hI hW hP

end Machine

end SSA
