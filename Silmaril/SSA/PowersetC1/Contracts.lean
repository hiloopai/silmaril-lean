module

public import Silmaril.SSA.AssertionIdeas.Contracts.Thms
public import Silmaril.SSA.PowersetComparison.Guarded.Thms

/-!
# Framed instruction laws for the guarded presentation of powerset C1

The postcondition insertion law of Neel Krishnaswami's
`lab-assertions-ideas.md`, §6.4, instantiated from the contracts of
`lab-assertions-powerset.md`, §§1.1 and 6.2. See NOTICES/KrishnaswamiSSA.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetC1

open _root_.SSA SSA.SepAlg AssertionPowerset AssertionIdeas PowersetComparison.Guarded
open CategoryTheory

variable {H : Type} [SepAlg H] {S : Sig} (C : Spec H S)

/-- In the full predicate logic both the ghost and the frame can depend
on the environment. Neither can depend on the result of the call. -/
inductive Instance : {Δ A B : Type} → Ops H S A B → (Δ ⟶ A) →
    Set (Δ × H) → Set ((Δ × B) × H) → Prop
  | framed {Δ : Type} (f : S.EOp) (u : Δ ⟶ C.impl.ty (S.esrc f))
      (e : ∀ d, (C.contract f (u d)).Ghost) (F : Δ → Set H) :
      Instance (f, C.impl.eop f) u
        {z | z.2 ∈ star ((C.contract f (u z.1)).pre (e z.1)) (F z.1)}
        {z | z.2 ∈ star ((C.contract f (u z.1.1)).post (e z.1.1) z.1.2) (F z.1.1)}

/-- Only declared contracts, with arbitrary frames. The code of a
symbol uses the same tag as `PowersetComparison.Guarded.symbols`. -/
def contracts : Abstract.Contracts (State.tests H) (Ops H S) := ⟨Instance C⟩

/-- Framed agreement of direct translations. Endpoint typings are
separate obligations, as in §4.1. -/
def GuardProof {Γ : Ctx S} {L : S.LTy} {P : S.CTy}
    (t s : LTm S Γ L P) (U : C.Refine Γ P) : Prop :=
  Abstract.Der (contracts C).theory (.gate (test C P U) ((symbols C).label t))
    (.gate (test C P U) ((symbols C).label s))

end Silmaril.SSA.PowersetC1
