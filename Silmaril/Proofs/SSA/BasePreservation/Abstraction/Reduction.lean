module

public import Silmaril.Proofs.SSA.BasePreservation.Abstraction.Reflect

/-! Discharge the lambda comparison at every candidate obstruction
in the one-address reduction, leaving only reflection. -/

public section

namespace SSA.BasePreservation.Abstraction.Proofs

open Ref SSA.Std Escape BaseStructure AddressTest
open BaseStructure.Standard (statement)

variable {N : Type} [DecidableEq N] [Infinite N]

theorem at_site (s : Site N) (c : Proven (wk Addr s.produce)) (a : Proven (wk Addr s.left))
    (b : Proven (wk Addr s.right)) (φ : Fx) :
    Proven (.eqLab s.L (.lam (RTm.slet (.lam s.r) s.c).wk) (.lam (statement s.P s.Q s.r).wk)
      (.arr Addr (s.P.star s.F).wk φ)) := by
  have eq := before s c a b
  apply (constant_eq (S := specs N) (fun _ _ _ _ h => h) eq).mpr
  exact ⟨.subEffectReg a (Fx.le_none _), .subEffectReg b (Fx.le_none _)⟩

theorem weakening_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔ ReflectsConstants N := by
  constructor
  · intro h Γ l L P r t e
    exact reflect (h _ Addr e)
  · intro h
    apply AddressTest.weakening_iff.mpr
    intro s _ _ c a b
    exact .conseqEq (h (at_site s c a b .none)) (fun _ _ u => u.1)

theorem fresh_iff :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
    (∀ {Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {r t : RTm (model N) Γ l .reg},
      Proven (.eqLab L (.lam r.wk) (.lam t.wk) (.arr Addr (P.wk.and Assn.fresh) .none)) →
      Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh))) := by
  constructor
  · intro h Γ l L P r t e
    exact reflect (h _ Addr e)
  · intro h
    apply AddressTest.weakening_iff.mpr
    intro s _ _ c a b
    exact h (.subEq (at_site s c a b .none) (.arr (fun _ _ x => x.1) (Fx.le_refl _)))

theorem failure {j : Site.J N} {A : sig.Ty} (d : Proven j) (hn : ¬ Proven (wk A j)) :
    ∃ (Γ : Ctx sig) (l : sig.LTy) (L : LTyR (model N) Γ l) (P : Assn (model N) Γ)
      (r t : RTm (model N) Γ l .reg), Proven (.eqReg L r t P) ∧
      (∀ φ, Proven (.eqLab L (.lam r.wk) (.lam t.wk) (.arr Addr P.wk φ))) ∧
      (∃ γ w, w ∈ ((P.wk (A := Addr)).and Assn.fresh).sat γ) ∧
      ¬ Proven (.eqReg (L.wk (A := Addr)) r.wk t.wk (P.wk.and Assn.fresh)) := by
  obtain ⟨s, _, _, c, a, b, eq, bad, _⟩ := AddressTest.failure d hn
  refine ⟨s.Γ, s.l, s.L, s.P.star s.F, _, _, eq, at_site s c a b, ?_, bad⟩
  by_contra hempty
  exact bad (.conseqEq (.botEq _ _) (fun γ w hw => hempty ⟨γ, w, hw⟩))

end SSA.BasePreservation.Abstraction.Proofs
