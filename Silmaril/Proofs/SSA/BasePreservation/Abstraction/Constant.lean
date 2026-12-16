module

public import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Body
public import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Delay

/-! Two applications of lambda inversion. For constant labels the
weakened *typings* at no grade suffice, even for an equation. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs
open Ref SSA.Std Escape BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l : sig.LTy} {S : Specs (model N)}
  {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg}
  {m : Mode} {φ ε : Fx} {A : sig.Ty}

local notation "D" => Der S (HeapTypicality.effects N)

theorem constant (d : D (.reg m L r P ε)) :
    D (.lab m L (.lam r.wk) (.arr A P.wk ε)) ↔ D (.reg m (L.wk (A := A)) r.wk P.wk Fx.none) := by
  refine ⟨body, fun h => ?_⟩
  have orig := toMode_reg d (Mode.Below.part _)
  have change := inline (.subEffectReg orig (Fx.le_none _)) (toMode_reg h (Mode.Below.part _))
  exact .eqEffectLab (.lam h) rfl (.effEqLab (.symmLab change) rfl rfl) (delayed A orig)

theorem constant_eq (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q)
    (d : D (.eqReg L r t P)) :
    D (.eqLab L (.lam r.wk) (.lam t.wk) (.arr A P.wk φ)) ↔
      D (.reg .part (L.wk (A := A)) r.wk P.wk Fx.none) ∧
      D (.reg .part (L.wk (A := A)) t.wk P.wk Fx.none) := by
  constructor
  · intro e
    obtain ⟨a, b⟩ := Endpoints.label ha e
    exact ⟨body a, body b⟩
  · rintro ⟨h, k⟩
    obtain ⟨a, b⟩ := Endpoints.region ha d
    have e := Der.transLab (inline a h).symmLab (.transLab (delayed_eq A d) (inline b k))
    exact .effEqLab e rfl rfl

theorem scheduler (N : Type) [DecidableEq N] [Infinite N] :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.lab .tot (.arr (.base SBase.val) .top .one) (.lam (Weakening.program N).wk) (.arr Addr .emp .detNb)) ∧
    ∀ (m : Mode) (φ : Fx), φ.det →
      ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.regionTyping N m φ)) := by
  refine ⟨?_, Weakening.no_region_det N⟩
  exact (constant (A := Addr) (Weakening.region_total N)).mpr
    (.subEffectReg (Grades.scheduler_wk N Addr).1 (Fx.le_none _))

end SSA.BasePreservation.Abstraction.Proofs
