module

public import Silmaril.Proofs.SSA.NonblockingPaths.Runs
public import Silmaril.SSA.ContextsComparison.Laws.Thms

/-! # Eliminate both the moving and fixed frames from the bound on exit names -/

public section

namespace SSA.NonblockingPaths.Proofs

open Nom SepAlg Machine

variable {A W X : Type} [DecidableEq A] [Infinite A] {S : ActSig}
  [NomSepAlg A W] [Nominal A X] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S W} {E : Env A W} {D G B N : Finset A} {c : Tree S.R X} {x : X}
  {h g w w' : W} {q q' : E.Q} {path : List (Move E)}

theorem framed_exit_names (hW : NomSepAlg.W1 A W) (hP : ∀ a, M.PersAct a) (hI : M.NoInvent)
    (hs : Supports (↑D : Set A) c) (hn : M.psiNb X D c h) (hj : Join h g w)
    (le : D ∪ supp w ⊆ G) (r : Runs M E G c w q path B N (Tree.ret x) w' q') :
    Disjoint B (G ∪ N) ∧ ∃ h', Join h' g w' ∧ supp (x, h') ⊆ D ∪ supp h ∪ B := by
  have ex := (forget r).exits rfl
  have hb : Disjoint B (D ∪ supp h ∪ supp g) := by
    rw [Finset.union_assoc, ← hW h g w hj]
    exact ex.disjoint.mono_right (le.trans Finset.subset_union_left)
  have nb := ContextsComparison.Laws.nb_base hW hP hI hs (P := {h}) (fun _ e => e.symm ▸ hn)
  obtain ⟨safe, _, bound⟩ := nb h rfl g w hj
  exact ⟨ex.disjoint, bound B x w' (ex.exits_alone hW hP safe) hb⟩

end SSA.NonblockingPaths.Proofs
