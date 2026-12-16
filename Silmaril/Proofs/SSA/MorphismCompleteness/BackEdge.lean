module

public import Silmaril.SSA.MorphismCompleteness.Rebase
public import Silmaril.SSA.AssertionFlowcharts.PureLoop.Thms

/-!
# Effect assumptions for loops with one transition

A new C3 example over Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/guides/ssa-morphism-grades.md`.
-/

public section

namespace Silmaril.SSA.MorphismCompleteness.Grades.Proofs

open _root_.SSA Ref
open AssertionCompleteness (realize ControlEq)
open AssertionFlowcharts.PureLoop (Control)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy} {A B : S.Ty}
    (sg : Specs I) (e : EffAlg I) (L : LTyR I Γ l)

private theorem collapse_loop (v : Tm S .pure Γ A) :
    Control sg e L (realize I (loop v)) (realize I (loop .unit)) .top := by
  let φ := e.fx (e.inhale (Γ := A :: Γ))
  let M : LTyR I Γ (.arr A) := .arr A .top φ
  let U : LTyR I Γ (.arr .unit) := .arr .unit .top .one
  let h : RTm I Γ (.arr .unit) (.lab (.arr A)) := .lam (.app .stoup .unit)
  let t : RTm I Γ (.prod l (.arr A)) (.lab (.arr A)) := .snd .stoup
  let u : RTm I Γ (.prod l (.arr .unit)) (.lab (.arr .unit)) := .snd .stoup
  have total : Der sg e (.lab .tot U h M) :=
    .lam (ε := e.inhale) (Der.stoup.app .unit (Fx.one_le _))
  have edge : Der sg e (.lab .part (.prod L U) (h.ssubst u) M) :=
    .lam (ε := e.inhale) ((Der.snd .stoup).app .unit (Fx.one_le _))
  have sq := ControlEq.andBeta2 (d1 := .snd (.pair (.fst .stoup) edge)) (d2 := edge)
  have dh : Der sg e (.lab .part L (h.ssubst (.fix .stoup u)) M) :=
    .lam (ε := e.inhale)
      ((Der.fix (M := U.wk) .stoup (.snd .stoup)).app .unit (Fx.one_le _))
  have sim : ∃ d : Der sg e (.eqLab L (.fix .stoup t) (h.ssubst (.fix .stoup u)) M), ControlEq d :=
    ⟨_, sq.fixSim (K := L) (M := M) (M' := U) (s := .stoup) (t := t) (t' := u) (h := h)
      (φ := .one) (φ' := .one) (φh := φ) (h1 := .inr ⟨trivial, trivial⟩)
      (d2 := Der.snd (m := .part) .stoup) (d3 := Der.snd (m := .part) .stoup) (d4 := total)
      (d5 := .fix .stoup (.snd .stoup)) (d6 := dh)⟩
  have eq := sim.choose_spec.congApp (v := v) (v' := v) (h2 := fun _ => rfl)
  have none : φ.le (e.fx (e.inhale (Γ := Γ))) :=
    ⟨fun p => (e.not_inhale _ p).elim, fun p => (e.not_inhale _ p).elim,
     fun p => (e.not_inhale _ p).elim⟩
  have endpt : Der sg e (.reg .part L (realize I (loop .unit)) .top e.inhale) :=
    (Der.fix (M := U) .stoup (.snd .stoup)).app .unit (Fx.one_le _)
  have beta : Control sg e L (.app (h.ssubst (.fix .stoup u)) v) (realize I (loop .unit)) .top :=
    ⟨_, ControlEq.arrBeta (v := v) (d1 := dh.app v none) (d2 := endpt)⟩
  exact ⟨_, eq.transReg beta.choose_spec⟩


/-- Two back edges may have completely different payload types. Both
loop bodies are projections. Their label promises discharge the second
guard of `fixSim` even if the total mediator has no predicates. -/
theorem loop_control (v : Tm S .pure Γ A) (w : Tm S .pure Γ B) (P : Assn I Γ) :
    Control sg e L (realize I (loop v)) (realize I (loop w)) P := by
  have a := (collapse_loop sg e L v).choose_spec
  have b := (collapse_loop sg e L w).choose_spec
  exact ⟨_, (a.transReg b.symmReg).conseqEq (h2 := fun _ _ _ => trivial)⟩

open AssertionFlowcharts.PureLoop (Transition run)

/-- Arbitrary repeated pure updates, with potentially restrictive exits.
For this syntax it suffices to find any grade in each context whose
self-join has the three predicates. No order or weakening law is required. -/
theorem transition_control (hj : ∀ Δ, ∃ a : e.E Δ, e.fx (e.join a a) = Fx.one)
    {C : S.Ty} {K : LTyR I Γ (.arr C)} {P : Assn I Γ}
    {f : Transition Γ A C} {g : Transition Γ B C} {x : Tm S .pure Γ A} {y : Tm S .pure Γ B}
    (eq : EqReg K (realize I (run f x)) (realize I (run g y)) P) :
    Control sg e K (realize I (run f x)) (realize I (run g y)) P := by
  let grade := fun Δ => (hj Δ).choose
  have h : AssertionFlowcharts.PureLoop.PureJoin I (rebase e grade) := fun Δ => (hj Δ).choose_spec
  exact control_iff.mp (AssertionFlowcharts.PureLoop.complete h eq)

end Silmaril.SSA.MorphismCompleteness.Grades.Proofs
