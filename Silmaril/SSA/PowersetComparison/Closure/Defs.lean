module

public import Silmaril.SSA.PowersetComparison.Transport.Thms
public import Silmaril.SSA.AssertionPowerset.Derived.Thms

/-! Testing the control rules of Neel Krishnaswami's powerset calculus
on contracts closed under heap extension. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison

open _root_.SSA SSA.SepAlg AssertionPowerset

variable {H X : Type} [SepAlg H] {S : Sig}

/-- Allow an arbitrary spare resource on each side of a contract. -/
def up (U : Set H) := star U Set.univ

def upPost (Q : Post H X) : Post H X := fun x => up (Q x)

/-- Every input extension satisfies the weakened framed guarantee. -/
def ValidUp (C : Spec H S) : Prop :=
  ∀ f a e, Triple (up ((C.contract f a).pre e)) (C.impl.eop f a) (upPost ((C.contract f a).post e))

end Silmaril.SSA.PowersetComparison
