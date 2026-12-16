module

public import Silmaril.SSA.AssertionPowerset.Ghost.Thms
public import Silmaril.SSA.AssertionPowerset.Completeness.Thms

/-!
# Neel Krishnaswami's original relative equality for λ_lab

The exploratory note `lab-assertions-ideas.md` (§§1–4) tests only
the initial heaps in the precondition. Keep the same catastrophic
outcomes, weakest preconditions and intrinsically typed source terms.
See [the notice](../../../NOTICES/KrishnaswamiSSA/README.md).
-/

@[expose] public section
namespace Silmaril.SSA.AssertionIdeas

open AssertionPowerset _root_.SSA _root_.SSA.SepAlg Silmaril.Relational.UB

universe u
variable {H X : Type u}

/-- The exit type matters to typing both sides. Only the precondition
restricts which initial heaps are compared. -/
structure Equation (P : Set H) (c d : Beh H X) (Q : Post H X) : Prop where
  left : P ⊆ raw c Q
  right : P ⊆ raw d Q
  agrees : Set.EqOn c d P

/-- Safety monotonicity and inclusion of framed outcomes on safe inputs. -/
def Local [SepAlg H] (c : Beh H X) : Prop :=
  ∀ h, c h ≠ ⊤ → ∀ g w, Join h g w →
    Catastrophic.wp (fun z => ∃ a, Out c h z.1 a ∧ Join a g z.2) (c w)

/-- Rejecting an exit gives no outcome. A fault in the prefix still propagates. -/
noncomputable def restrictExits (Q : Post H X) (c : Beh H X) : Beh H X :=
  seq c fun x => Ghost.guard (Q x) (ret x)

/-- Turn the *final* catastrophic fault into an explicit error exit. Its
heap is the input heap. This is an observation, not a change to bind. -/
noncomputable def report (c : Beh H X) : Beh H (Option X) := fun h =>
  @ite _ (c h = ⊤) (Classical.propDecidable _) (ret none h)
    (Catastrophic.map (fun z => (some z.1, z.2)) (c h))

def success (Q : Post H X) : Post H (Option X)
  | none => ∅
  | some x => Q x

variable [SepAlg H] {S : Sig} (C : Spec H S) {Γ : Ctx S} {L : S.LTy} {K : S.CTy}

/-- One judgment for regions and for label records of any arity. -/
def Relative (t s : LTm S Γ L K) (U : C.Refine Γ K) (Q : C.Refine Γ (.lab L)) : Prop :=
  ∀ γ x, Equation (U γ x) (C.run t γ x) (C.run s γ x) (Q γ)

end Silmaril.SSA.AssertionIdeas
