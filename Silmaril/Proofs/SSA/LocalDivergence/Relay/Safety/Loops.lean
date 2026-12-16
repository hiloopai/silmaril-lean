module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Safety.Defs
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Support.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Parent

/-!
# Invariants for both relay programs

Returning the private key or dropping it preserves the same share.
The support, machine and safety hypotheses are those of Neel Krishnaswami's
pool calculus. See NOTICES/KrishnaswamiSSA for attribution and source revision.
-/

public section
namespace SSA.LocalDivergence.Relay.Proofs.Safety
open Nom SepAlg
open scoped ProdAlg

theorem unif : Pool.UnifHyp engine sem J J' params source target project where
  hW := w1
  hM := persAct
  hE := equivariant
  hI := noInvent
  hsem := sem_smul
  hJ := fun _ _ _ _ h => h
  hJ' := fun _ _ _ _ h => h
  hcs := supports_source
  hcs' := supports_target
  hτs := supports_project
  hc := by
    intro D e p hD he hp
    have hs := supports_source.apply_of hD (Tree.supports_of_ret he)
    rw [source] at hs ⊢
    refine safe_parent ?_ hs hp
    exact fun _ _ _ _ hs' hp' => Machine.safeD_ret hs' hp'
  hc' := by
    intro D a p hD ha hp
    have hs := supports_target.apply_of hD (Tree.supports_of_ret ha)
    rw [target] at hs ⊢
    refine safe_parent ?_ hs hp
    exact fun _ _ _ _ hs' hp' => Machine.safeD_ret hs' hp'
  hτJ := fun _ _ _ h => h

end SSA.LocalDivergence.Relay.Proofs.Safety
