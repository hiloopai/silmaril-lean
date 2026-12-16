module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Traces

/-! Reapply simulation with the same mediator at two contracts.
Preserve the effect bounds of both single-round typings. -/

public section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation Binary
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j j' : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V : LTyR (model N) Γ k}
    {t : RTm (model N) Γ l (.lab k)} {p q : Spine}

private theorem graded (M V : LTyR (model N) Γ k) (φ ψ : Fx) :
    (M.set φ).meet (V.set ψ) = (M.meet V).set (φ.both ψ) := by
  induction M with
  | top | arr => cases V; rfl
  | prod _ _ a b => cases V; exact congrArg₂ LTyR.prod (a _) (b _)

private theorem rounds {m : Mode} {φ ψ : Fx}
    (a : Proven (.lab m (L.set .one) t (M.set φ)))
    (b : Proven (.lab m (K.set .one) t (V.set ψ))) :
    Proven (.lab m ((L.meet K).set .one) t ((M.meet V).set (φ.both ψ))) := by
  rw [← graded]
  exact (a.narrowLab ((bound_left L K).set .one)).meet (b.narrowLab ((bound_right L K).set .one))

variable {D E : LTyR (model N) Γ j} {X Y : LTyR (model N) Γ j'}
    {s : RTm (model N) Γ l (.lab j)} {r : RTm (model N) Γ (.prod j k) (.lab k)}
    {v : RTm (model N) Γ (.prod j j') (.lab j')} {h : RTm (model N) Γ j' (.lab k)}
    {a b c d : Mode} {φ φ' φh ψ ψ' ψh : Fx}

theorem simulation
    (side : (φh.det ∧ ψh.det) ∨ ((φ.det ∧ ψ.det) ∧ (φ'.nb ∧ ψ'.nb)))
    (r₁ : Proven (.lab a ((D.prod M).set .one) r (M.set φ)))
    (r₂ : Proven (.lab b ((E.prod V).set .one) r (V.set ψ)))
    (v₁ : Proven (.lab c ((D.prod X).set .one) v (X.set φ')))
    (v₂ : Proven (.lab d ((E.prod Y).set .one) v (Y.set ψ')))
    (h₁ : Proven (.lab .tot (X.set .one) h (M.set φh)))
    (h₂ : Proven (.lab .tot (Y.set .one) h (V.set ψh)))
    (f₁ : Proven (.lab .part L (.fix s r) M)) (f₂ : Proven (.lab .part L (.fix s r) V))
    (g₁ : Proven (.lab .part L (h.ssubst (.fix s v)) M)) (g₂ : Proven (.lab .part L (h.ssubst (.fix s v)) V))
    (e : Proven (.eqLab (.prod (D.meet E) (X.meet Y))
      (r.ssubst (.pair (.fst .stoup) (h.ssubst (.snd .stoup)))) (h.ssubst v) (M.meet V))) :
    Proven (.eqLab L (.fix s r) (h.ssubst (.fix s v)) (M.meet V)) :=
  .fixSim (φ := φ.both ψ) (φ' := φ'.both ψ') (φh := φh.both ψh) side
    (rounds (toMode_lab r₁ (.part _)) (toMode_lab r₂ (.part _)))
    (rounds (toMode_lab v₁ (.part _)) (toMode_lab v₂ (.part _)))
    (rounds h₁ h₂) (f₁.meet f₂) (g₁.meet g₂) e

end SSA.WitnessCuts.Proofs
