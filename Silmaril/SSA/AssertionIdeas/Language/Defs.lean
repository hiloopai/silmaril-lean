module

public import Silmaril.SSA.AssertionIdeas.Guards
public import Silmaril.SSA.AssertionPowerset.Erasure.Thms
public import Silmaril.SSA.AssertionPowerset.HeapRules.Thms

/-! # Target D of Neel Krishnaswami's assertion ideas (§6.8) -/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset _root_.SSA

universe u
variable {H X : Type u} [SepAlg H] {S : Sig} (C : Spec H S)
  {Γ : Ctx S} {L : S.LTy} {K : S.CTy}

/-- Each postcondition can serve as a ghost. This maximal valid
specification is used to prove locality independently of the declared specs. -/
def maximal (c : Beh H X) : Contract H X := ⟨Post H X, wp c, id⟩

@[reducible] noncomputable def saturated : Spec H S :=
  ⟨C.impl, fun f a => maximal (C.impl.eop f a)⟩

def excluding (z : X × H) : Post H X := fun x => {a | (x, a) ≠ z}

/-- Target D with all predicates available. The algebraic branch reuses the
framed calculus without its Ext rule. The new Ext rule asks for ordinary
entailments on the *bare* precondition using calculated requirements. -/
inductive Derives (G : C.Schemas) (t s : LTm S Γ L K)
    (U : C.Refine Γ K) (Q : C.Refine Γ (.lab L)) : Prop
  | algebra : C.Proves G false t s U Q → Derives G t s U Q
  | ext : C.Typed t U Q → C.Typed s U Q →
      (∀ γ x z, U γ x ∩ C.need t γ x (excluding z) = U γ x ∩ C.need s γ x (excluding z)) →
      Derives G t s U Q

end Silmaril.SSA.AssertionIdeas
