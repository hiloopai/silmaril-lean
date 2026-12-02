module

public import Silmaril.Logic.Milawa.RulePremises.Defs
import Silmaril.Proofs.Logic.Milawa.RulePremises

public section

namespace Silmaril.Milawa
universe u v

variable {Formula : Type u} {Proof : Formula → Type v} [DecidableEq Formula]

theorem ProofList.find_isSome {available : List Formula} (proofs : ProofList Proof available)
    (claim : Formula) : (proofs.find claim).isSome = true ↔ claim ∈ available :=
  Proofs.find_isSome proofs claim

theorem ProofList.select_isSome {available : List Formula} (proofs : ProofList Proof available)
    (needed : List Formula) :
    (proofs.select needed).isSome = true ↔ ∀ f ∈ needed, f ∈ available :=
  Proofs.select_isSome proofs needed

theorem mem_keepLast (f : Formula) (goals : List Formula) :
    f ∈ keepLast goals ↔ f ∈ goals :=
  Proofs.mem_keepLast f goals

theorem keepLast_nodup (goals : List Formula) : (keepLast goals).Nodup :=
  Proofs.keepLast_nodup goals

theorem RulePremises.reuseResidual_isSome (premises : RulePremises Formula) (claim : Formula)
    (proofs : ProofList Proof premises.ordered) :
    (premises.reuseResidual claim proofs).isSome = true ↔ premises.residual = some claim :=
  Proofs.reuseResidual_isSome premises claim proofs

end Silmaril.Milawa
