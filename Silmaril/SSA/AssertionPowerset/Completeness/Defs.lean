module

public import Silmaril.SSA.AssertionPowerset.Equations.Thms

/-! # A primitive criterion for relative completeness (C4) -/

@[expose] public section

namespace Silmaril.SSA.AssertionPowerset

universe u
variable {H X : Type u}

/-- Safety and demonic postcondition on the initial heap alone. -/
def raw (c : Beh H X) (Q : Post H X) : Set H :=
  {h | Silmaril.Relational.UB.Catastrophic.wp (fun p => p.2 ∈ Q p.1) (c h)}

/-- Every successful primitive test on a bare heap is justified by a
declared ghost and local frame. No condition on compound terms is assumed. -/
def Spec.Precise [SSA.SepAlg H] {S : SSA.Sig} (C : Spec H S) : Prop :=
  ∀ f a Q, raw (C.impl.eop f a) Q ⊆ (C.contract f a).req Q

end Silmaril.SSA.AssertionPowerset
