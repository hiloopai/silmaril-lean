module

public import Silmaril.SSA.Krishnaswami.Cat.FreydEquiv.Thms
public import Silmaril.SSA.Krishnaswami.Complete.Complete.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Freyd.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

/-- A statement about all interpretations in an indexed Elgot Freyd category can be checked on an
equal one. -/
private theorem forall_interp_of_eq {V : Type u} [Category.{0} V] [CartesianMonoidalCategory V]
    [Distributive V] {K K' : IndexedElgotFreyd.{0} V} (e : K' = K)
    {P : ∀ K : IndexedElgotFreyd.{0} V, Interp S K → Prop} (h : ∀ I : Interp S K', P K' I)
    (I : Interp S K) : P K I := by
  subst e
  exact h I

theorem Eqv.proof_iff_interp_elgotFreyd {Γ : Ctx S} {A : S.Ty} {a a' : Tm S .imp Γ A} :
    a ≈ a' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interp a = I.interp a' :=
  ⟨fun h _ _ _ _ _ I => I.sound h, fun h =>
    Eqv.complete fun V _ _ _ K I =>
      forall_interp_of_eq (P := fun _ I => I.interp a = I.interp a') K.toElgotFreyd_toIndexed
        (h V K.toElgotFreyd) I⟩

theorem LEqv.proof_iff_interp_elgotFreyd {Γ : Ctx S} {L : S.LTy} {P : S.CTy} {u u' : LTm S Γ L P} :
    LEqv u u' ↔ ∀ (V : Type) [Category.{0} V] [CartesianMonoidalCategory V] [Distributive V]
      (F : ElgotFreyd.{0} V) (I : Interp S F.toIndexed), I.interpL u = I.interpL u' :=
  ⟨fun h _ _ _ _ _ I => I.sound_lab h, fun h =>
    LEqv.complete fun V _ _ _ K I =>
      forall_interp_of_eq (P := fun _ I => I.interpL u = I.interpL u') K.toElgotFreyd_toIndexed
        (h V K.toElgotFreyd) I⟩

end SSA
