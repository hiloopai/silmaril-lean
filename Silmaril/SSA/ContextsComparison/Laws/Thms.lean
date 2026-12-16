module

public import Silmaril.SSA.Krishnaswami.Thread.PsiNb.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiDet.Thms
public import Silmaril.SSA.Krishnaswami.Run.Behave.Thms
import Silmaril.Proofs.SSA.ContextsComparison.Laws.Names

/-! # Recovering Neel Krishnaswami's name clause by projection to the owned part -/

public section

namespace SSA.ContextsComparison.Laws

open Nom SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W X : Type}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {M : Machine 𝔸 S W} {c : Tree S.R X} {D B : Finset 𝔸} {x : X} {w w' : W}

/-- Concurrent §5.8 and L3. With a supported segment and persistent,
non-inventing steps, the state-based predicate implies the full base
predicate, including its name and frame clause. -/
theorem nb_base (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {P : Set W} (hs : Supports (↑D : Set 𝔸) c) (hn : ∀ h ∈ P, psiNb M X D c h) : M.Nb D c P :=
  Proofs.nb_base hW hP hI hs hn

/-- For a moving frame the bound uses only the thread's fresh names.
The environment's fresh names do not enter the bound. Safety alone on
the owned part suffices for the name clause. -/
theorem exit_names (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) (hI : M.NoInvent)
    {E : Env 𝔸 W} {G N : Finset 𝔸} {q q' : E.Q} (hs : Supports (↑D : Set 𝔸) c)
    (safe : ¬ M.Faults c w) (ex : M.AExits E G c w q B N x w' q') :
    Disjoint B (G ∪ N) ∧ supp (x, w') ⊆ D ∪ supp w ∪ B :=
  ⟨ex.disjoint, (ex.exits_alone hW hP safe).supp_subset_union hI hs⟩

end SSA.ContextsComparison.Laws
