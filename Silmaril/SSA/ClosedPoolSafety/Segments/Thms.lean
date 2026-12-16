module

public import Silmaril.SSA.ClosedPoolSafety.Segments.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
import Silmaril.Proofs.SSA.ClosedPoolSafety.Segments.Laws
import Silmaril.Proofs.SSA.ClosedPoolSafety.Segments.Implication

/-! The effect laws and per-step invariant for all-runs nonblocking. -/

public section

universe u

namespace SSA.ClosedPoolSafety

open Nom SepAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type u} [Nominal 𝔸 X]

/-- An action invariant on a tree holds on each reachable subtree. -/
theorem acts_of_reaches {A : S.Act → Prop} {t t' : Tree S.R X} {w w' : W}
    (ha : Machine.Acts A t) (hr : M.Reaches t w t' w') : Machine.Acts A t' :=
  Proofs.acts_of_reaches ha hr

theorem mustNb_names (hE : M.Equivariant) : M.SegNames (mustNb M) :=
  Proofs.mustNb_names hE

/-- Safety, return, frame, sequencing and iteration. -/
theorem mustNb_laws (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) :
    M.SegLaws (mustNb M) :=
  Proofs.mustNb_laws hE hW hP

/-- Every outcome of a framed step preserves the frame and the predicate. -/
theorem mustNb_step (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D D' B : Finset 𝔸} {c c' : Tree S.R X} {h g w w' : W}
    (hn : mustNb M X D c h) (hj : Join h g w) (hs : M.Step c w B c' w') :
    ∃ h', Join h' g w' ∧ mustNb M X D' c' h' :=
  Proofs.mustNb_step hW hP hn hj hs

theorem mustNb_op {a : S.Act} {h : W} (D : Finset 𝔸)
    (H : ∀ g w, Join h g w → ∃ O, M.step a w = some O ∧ O ≠ ∅) :
    mustNb M (S.R a) D (Tree.op a) h :=
  Proofs.mustNb_op D H

/-- On finitely supported trees the universal test implies the original environment test. -/
theorem mustNb_psiNb (hE : M.Equivariant) (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a)
    {D : Finset 𝔸} {c : Tree S.R X} {h : W}
    (hc : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) c) (hn : mustNb M X D c h) : M.psiNb X D c h :=
  Proofs.mustNb_psiNb hE hW hP hc hn

end SSA.ClosedPoolSafety
