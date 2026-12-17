module

public import Silmaril.SSA.BasePreservation.ProtectedNames.Visibility.Thms

/-! # Bind a logical witness in an SSA implementation

New constructions for **Neel Krishnaswami**'s base *ssa-v2*, S2 and
one-name replacement. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
noncomputable section
namespace SSA.BasePreservation.WitnessPrograms
open Ref SSA.Std CallDomain
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {B : sig.Ty} {l : sig.LTy}

/-- On each enabled environment one witness serves all admitted heaps.
The witness need not be unique or given by an equivariant function. -/
def Covers (R : Assn (model N) Γ) (H : Assn (model N) (B :: Γ)) : Prop :=
  ∀ γ, (R.sat γ).Nonempty → ∃ a, R.sat γ ⊆ H.sat (γ, a)

/-- Offer the empty footprint with any witness admitting all the inputs.
Off the input domain, offer every witness. -/
def offer (R : Assn (model N) Γ) (H : Assn (model N) (B :: Γ)) : Assn (model N) (B :: Γ) :=
  except .emp (enabled (except R.wk H))

/-- Receive a witness, give back the empty footprint and use the
witness in the program. Only the unit reply of the exhale is ignored. -/
def run (R : Assn (model N) Γ) (H : Assn (model N) (B :: Γ)) (t : RTm (model N) (B :: Γ) l .reg) :
    RTm (model N) Γ l .reg :=
  .inhale B (offer R H) (.exhale .unit (offer R H).wk t.wk)

end SSA.BasePreservation.WitnessPrograms
