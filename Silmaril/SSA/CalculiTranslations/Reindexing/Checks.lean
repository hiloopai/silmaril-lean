module

public import Silmaril.SSA.CalculiTranslations.Reindexing.Thms
public import Silmaril.SSA.Krishnaswami.Model.Rel.Thms

/-!
# Translation without the fixed-point law

Keep the actual primitives and pure return of Krishnaswami's relational
model. Replace its iterator by the relation with no finite exits.
-/

@[expose] public section

namespace SSA.CalculiTranslations.Reindexing

open CategoryTheory TypeModel

variable {S : Sig} (I : Interp S rel.{0})

/-- Reindexing holds even if the loop never returns. -/
def noExit : Operations I rel.toIndexedFreyd where
  op := I.eop
  loop _ := fun _ => ∅
  pull_loop _ _ := rfl

/-- A body that exits immediately. -/
def exitNow : Unit × Unit → Set (Unit ⊕ Unit) := fun _ => {Sum.inl ()}

/-- The fixed-point equation fails, already on unit state. -/
theorem noExit_not_fix :
    (noExit I).loop (Δ := Unit) (A := Unit) (B := Unit) exitNow ≠
      Rel.bind exitNow (Rel.case (Rel.pure Prod.snd)
        (fun p => (noExit I).loop (Δ := Unit) (A := Unit) (B := Unit) exitNow (p.1.1, p.2))) := by
  intro h
  have e := congrFun h ((), ())
  exact (congrArg (fun s : Set Unit => () ∈ s) e).mpr ⟨.inl (), rfl, rfl⟩

-- Arbitrary procedures, including nested loops, still translate correctly.
example {Γ : Ctx S} {L : S.LTy} (r : Reg S Γ L) :
    (noExit I).control (r.D.C (LTm.dispatch L (.var .z) .stoup)) = (noExit I).control r :=
  (noExit I).control_C_D r

-- Start from pure data alone. No Elgot operator is supplied on K.
example {V : Type} [Category V] [CartesianMonoidalCategory V]
    [Distributive V] (K : IndexedFreyd V)
    (base : S.Base → V)
    (pop : ∀ p, (S.psrc p).interp base ⟶ (S.ptrg p).interp base)
    (F : Operations (values base pop) K) {Γ : Ctx S} {A : S.Ty} {L : S.LTy}
    (a : Tm S .imp Γ A) (r : Reg S (A :: Γ) L) :
    F.control (a.C r) = K.bind (F.direct a) (F.control r) :=
  F.control_C a r

end SSA.CalculiTranslations.Reindexing
