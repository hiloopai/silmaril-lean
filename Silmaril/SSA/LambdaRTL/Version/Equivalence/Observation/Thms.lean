module

public import Silmaril.SSA.LambdaRTL.Version.Equivalence.Observation.Defs

/-! Two observation-preserving translations give inverse corridors. Adequacy transports
this isomorphism to the execution institutions with exactly the same program maps. -/

@[expose] public section

namespace Silmaril.SSA.LambdaRTL.Version.Equivalence

open CategoryTheory Silmaril.Logic.Institution
open Silmaril.SSA.LambdaRTL.Institution

/-- Bundle a room functor over instruction signatures as an object of coINS. -/
def named (I : Sig ⥤ Room.{0, 0, 0}) : CoIns.{1, 0, 0, 0, 0} :=
  ⟨Sig, I⟩

/-- Package either normalization or adequacy as mutually inverse institution comorphisms. -/
def inCoIns {I J : Sig ⥤ Room.{0, 0, 0}} (e : I ≅ J) : named I ≅ named J where
  hom := ⟨𝟭 Sig, e.hom⟩
  inv := ⟨𝟭 Sig, e.inv⟩
  hom_inv_id := congrArg (fun ρ : I ⟶ I => (⟨𝟭 Sig, ρ⟩ : named I ⟶ named I)) e.hom_inv_id
  inv_hom_id := congrArg (fun ρ : J ⟶ J => (⟨𝟭 Sig, ρ⟩ : named J ⟶ named J)) e.inv_hom_id

theorem inCoIns_trans {I J K : Sig ⥤ Room.{0, 0, 0}} (e : I ≅ J) (g : J ≅ K) :
    inCoIns (e.trans g) = (inCoIns e).trans (inCoIns g) := rfl

namespace Presentation

variable {M : Type → Type} [Monad M] {α Input Output F G J : Type}
variable (P : Presentation M α Input Output)

theorem class_ext {p q : P.Class F} (h : ∀ m i, P.value m p i = P.value m q i) : p = q := by
  induction p, q using Quotient.inductionOn₂
  exact Quotient.sound h

@[simp] theorem value_map (h : F → G) (m : LawfulModel M α G) (p : P.Class F) (i : Input) :
    P.value m (P.map h p) i = P.value (m.reduct h) p i :=
  Quotient.inductionOn p fun r => P.reduct h m r i

theorem map_id (p : P.Class F) : P.map id p = p :=
  P.class_ext fun m i => P.value_map id m p i

theorem map_comp (h : F → G) (k : G → J) (p : P.Class F) :
    P.map (k ∘ h) p = P.map k (P.map h p) :=
  P.class_ext fun m i => by simp only [value_map]; rfl

/-- Comparisons with any relation, including equality or refinement. -/
def institution (R : Output → Output → Prop) : Inst.{1, 0, 0, 0, 0} where
  Sign := Sig
  I :=
    { obj := P.room R
      map h := ⟨fun j => (P.map h j.1, P.map h j.2), lawfulReductFunctor h, fun m j => by
        change (∀ i, R (P.value m.as (P.map h j.1) i) (P.value m.as (P.map h j.2) i)) ↔ _
        simp only [value_map]; rfl⟩
      map_id S := Room.hom_ext (funext fun j => Prod.ext (P.map_id j.1) (P.map_id j.2))
        (lawfulReductFunctor_id S.ops)
      map_comp h k := Room.hom_ext (funext fun j => Prod.ext (P.map_comp h k j.1) (P.map_comp h k j.2))
        (lawfulReductFunctor_comp h k) }

variable {P} {Q : Presentation M α Input Output}
variable (f : P.Translation Q) (g : Q.Translation P) (R : Output → Output → Prop)

@[simp] theorem Translation.value_onClass (m : LawfulModel M α F) (p : P.Class F) (i : Input) :
    Q.value m (f.onClass p) i = P.value m p i :=
  Quotient.inductionOn p fun r => f.correct m r i

theorem Translation.natural (h : F → G) (p : P.Class F) :
    f.onClass (P.map h p) = Q.map h (f.onClass p) :=
  Q.class_ext fun _ _ => by simp only [value_map, Translation.value_onClass]

theorem Translation.roundTrip (p : P.Class F) : g.onClass (f.onClass p) = p :=
  P.class_ext fun _ _ => by simp only [Translation.value_onClass]

def Translation.classEquiv (F : Type) : P.Class F ≃ Q.Class F :=
  ⟨f.onClass, g.onClass, f.roundTrip g, g.roundTrip f⟩

theorem Translation.sat_iff (S : Sig) (m : Discrete (LawfulModel M α S.ops)) (p q : P.Class S.ops) :
    (Q.room R S).Sat m (f.onClass p, f.onClass q) ↔ (P.room R S).Sat m (p, q) := by
  simp only [room, Translation.value_onClass]

def Translation.corridor (S : Sig) : P.room R S ⟶ Q.room R S :=
  ⟨fun j => (f.onClass j.1, f.onClass j.2), 𝟭 _, fun m j => f.sat_iff R S m j.1 j.2⟩

def Translation.roomIso (S : Sig) : P.room R S ≅ Q.room R S where
  hom := f.corridor R S
  inv := g.corridor R S
  hom_inv_id := Room.hom_ext (funext fun j => Prod.ext (f.roundTrip g j.1) (f.roundTrip g j.2)) rfl
  inv_hom_id := Room.hom_ext (funext fun j => Prod.ext (g.roundTrip f j.1) (g.roundTrip f j.2)) rfl

/-- Natural isomorphism over the identity signature functor, with identity model maps. -/
def Translation.iso : (P.institution R).I ≅ (Q.institution R).I :=
  NatIso.ofComponents (f.roomIso g R) fun {_ _} h =>
    Room.hom_ext (funext fun j => Prod.ext (f.natural h j.1) (f.natural h j.2)) rfl

variable (E : P.Execution) (H : Q.Execution)

def Execution.iso : (E.presentation.institution R).I ≅ (P.institution R).I :=
  E.toDenotation.iso E.ofDenotation R

theorem Translation.execute_square (p : E.presentation.Class F) :
    H.toDenotation.onClass ((f.execute E H).onClass p) = f.onClass (E.toDenotation.onClass p) :=
  Quotient.inductionOn p fun _ => rfl

/-- Equality of the two composites of natural isomorphisms, including their inverses. -/
theorem square :
    ((f.execute E H).iso (g.execute H E) R).trans (H.iso R) = (E.iso R).trans (f.iso g R) := by
  apply Iso.ext; apply NatTrans.ext; funext S
  exact Room.hom_ext (funext fun j => Prod.ext (f.execute_square E H j.1) (f.execute_square E H j.2)) rfl

end Presentation
end Silmaril.SSA.LambdaRTL.Version.Equivalence
