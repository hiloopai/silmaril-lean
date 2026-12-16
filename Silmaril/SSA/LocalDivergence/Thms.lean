module

public import Silmaril.SSA.LocalDivergence.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Frame
import Silmaril.Proofs.SSA.LocalDivergence.Suffix

/-! # Divergence of Neel Krishnaswami's pools with local actions -/

public section
namespace SSA.LocalDivergence
universe u
open Nom Pool SepAlg
open scoped ProdAlg
variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [Nominal A X]
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {D B N : Finset A} {σ σ' : Cfg A S W F X} {g g' : Part A W F} {t : A}

/-- A compatible replacement frame preserves the thread, fresh set,
updated known names and entire successor pool of each step. -/
theorem step (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ g) (hσ : Supports (↑D : Set A) σ)
    (hg : supp g ⊆ D) (hg' : supp g' ⊆ D) (hf : Fits sem σ g')
    (h : Step M sem σ g t B N σ') (hd : Disjoint B D) :
    ∃ N', Step M sem σ g' t B N' σ' ∧ D ∪ N' = D ∪ N :=
  Proofs.step hw hl hs hσ hg hg' hf h hd

variable {E : Env A W F X} {q q' : E.Q}

/-- A turn is possible exactly when it is possible in some compatible frame.
The table, pool and next set of known names agree literally. -/
theorem edge (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) {K : Finset A} :
    (sys M sem E).step (D, σ, q) (K, σ', q') ↔ q' = q ∧
      (autonomous M sem).step (D, σ) (K, σ') :=
  Proofs.edge hw hl hs hσ hg

/-- After the last move, existential choices of frames on individual
steps can be replaced by one fixed frame on the entire divergence witness. -/
theorem suffix (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hσ : Supports (↑D : Set A) σ)
    (hg : supp (E.part q) ⊆ D) :
    (sys M sem E).Div (D, σ, q) ↔ (autonomous M sem).Div (D, σ) :=
  Proofs.suffix hw hl hs hσ hg

/-- Only the finite prefix needs the environment. The suffix can use
a different compatible frame at every turn, even with infinitely many forks. -/
theorem divAt [MulAction (FinPerm A) E.Q] (hw : NomSepAlg.W1 A W) (hl : ∀ a, M.LocalAct a)
    (hs : Good M sem D σ (E.part q)) (hk : Known E D σ q) :
    DivAt M sem E D σ q q' ↔ ∃ K u, (sys M sem E).Reach (D, σ, q) (K, u, q') ∧
      (autonomous M sem).Div (K, u) :=
  Proofs.divAt hw hl hs hk

end SSA.LocalDivergence
