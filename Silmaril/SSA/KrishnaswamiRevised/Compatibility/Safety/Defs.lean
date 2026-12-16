module

public import Silmaril.SSA.Krishnaswami.Thread.TEqRefl.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.TEq.Thms

/-!
# A release followed by a stop

Silmaril's example for comparing two revisions of Neel Krishnaswami's
thread semantics. The continuation is his `Machine.stopTree`.
-/

@[expose] public section

universe u

namespace SSA.Machine

open Nom

/-- Release lock `ℓ` and stop without inspecting the resulting part. -/
noncomputable def releaseThenStop {𝔸 : Type u} (Fml : Type u) (S : ActSig.{u})
    (X : Type u) [DecidableEq 𝔸] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Fml] [Nominal 𝔸 X] (ℓ : 𝔸) :
    Tree (thrSigF 𝔸 Fml S).R X :=
  Tree.node (⟨.inr .release, ℓ⟩ : (thrSigF 𝔸 Fml S).Act) fun _ => stopTree 𝔸 Fml S X

end SSA.Machine
