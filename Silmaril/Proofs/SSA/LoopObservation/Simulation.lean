module

public import Silmaril.SSA.LoopObservation.Projection.Defs
import Silmaril.SSA.KrishnaswamiRunOrder.Compatibility.Derivations.Thms
import Silmaril.SSA.LoopRetraction.Thms
import Silmaril.Proofs.SSA.LoopObservation.Projection

/-! Implement the §4.1 convention and cancel the two bindings at
common effect annotations. No law changes table in the cancellation. -/

public section

namespace SSA.LoopRetraction.Proofs

open Designated Designated.Ref SepAlg
open scoped ProdAlg
open SSA.Ref (CRuleD16)
variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes}
  {I : Interpretation A B W} {T : ThrModel I N}
  {Γ : Ctx S} {ξ : Comp Γ} {l k m n : S.LTy}
  {E : CEffAlg T} {Ax : CAx T} {Sg : Specified.Ref.OpSpecs T}
  {R : Bool → CRuleD16 → Prop} {b : Bool}
  {L : LTyR T.parts Γ l} {K : LTyR T.parts Γ k} {M : LTyR T.parts Γ m} {M' : LTyR T.parts Γ n}
  {s : CTm T Γ ξ l (.lab k)} {t : CTm T Γ ξ (.prod k m) (.lab m)}
  {u : CTm T Γ ξ (.prod k n) (.lab n)}
  {h : CTm T Γ ξ n (.lab m)} {π : CTm T Γ ξ m (.lab n)}

private theorem wkSeq (L : LTyR T.parts Γ l) (X : S.Ty) :
    (L.wk (A := X)).seq Fx.none = (L.set Fx.none).wk := by
  induction L with
  | top => rfl
  | prod _ _ ih ik => exact congrArg₂ LTyR.prod ih ik
  | arr _ _ φ =>
    have e : φ.both Fx.none = Fx.none := by simp only [Fx.both, Fx.none, and_false]
    exact congrArg _ e

private theorem hide (M : LTyR T.parts Γ m) :
    SubD ((M.wk (A := .base T.tid)).seq Fx.none).ex (M.set Fx.none) := by
  apply subNone
  intro γ x w hw
  rw [LTyR.at_ex]
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  refine ⟨T.tidN.of a, ?_⟩
  rwa [LTyR.at_seq, LTyR.at_wk]

private theorem allowSet (allow : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M') :
    R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames (M'.set Fx.none) := by
  rcases allow with a | ⟨a, p⟩
  · exact .inl a
  · exact .inr ⟨a, fun γ x y w hw => p γ x y w (by rwa [LTyR.at_set] at hw)⟩

theorem erase (H : Lockset.Ref.StoupRules Sg E Ax R)
    (hs : Endpoint (Lockset.Ref.CDerOn Sg E Ax R) L s K) :
    Lockset.Ref.CDerOn Sg E Ax R (.lab .part (L.set Fx.none) s (K.set Fx.none)) := by
  obtain ⟨U,V,hl,hk,d⟩ := hs
  rw [← hl, ← hk]
  have g := H.wkG d (.base T.tid)
  have slow := (g.then_lab (E.joinT (.var .z))).mono (H.noThen_sub (fun _ _ h => h))
  rw [joinFx, wkSeq U] at slow
  exact .subLab (H.gen _ rfl) .part (.exLab (H.gen _ rfl) .part slow) (hide V)

theorem eraseRun (H : RunOrder.Ref.StoupRules Sg E Ax R)
    (hs : Endpoint (RunOrder.Ref.CDerOn Sg E Ax R) L s K) :
    RunOrder.Ref.CDerOn Sg E Ax R (.lab .part (L.set Fx.none) s (K.set Fx.none)) := by
  obtain ⟨U,V,hl,hk,d⟩ := hs
  rw [← hl, ← hk]
  have g := H.wkG d (.base T.tid)
  have slow := (g.then_lab (E.joinT (.var .z))).mono (H.noThen_sub (fun _ _ h => h))
  rw [joinFx, wkSeq U] at slow
  exact .subLab (H.gen _ rfl) .part (.exLab (H.gen _ rfl) .part slow) (hide V)

private theorem projected {μ : Mode} (pure : π.Pure)
    (dp : Lockset.Ref.CDer Sg E Ax (.lab μ (M.set Fx.none) π (M'.set Fx.none))) :
    RunOrder.Ref.CDerOn Sg E Ax PureRules (.lab .part (M.set Fx.none) π (M'.set Fx.none)) := by
  have d := projection (ν := .part) pure dp
  rwa [LTyR.set_set] at d

private theorem endpoint {D : CJudg T E → Prop} (d : D (.lab .part (L.set Fx.none) s (K.set Fx.none))) :
    Endpoint D L s K :=
  ⟨_, _, LTyR.set_set _ _ _, LTyR.set_set _ _ _, d⟩

theorem simulate (H : Lockset.Ref.StoupRules Sg E Ax R) (D : Steps R b)
    (inc : ∀ b c, PureRules b c → R b c) (eff : R b .effLab)
    (allow : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M')
    (d : MapBack (Lockset.Ref.CDerOn Sg E Ax R) b L K M M' s t u h π)
    (target : Endpoint (Lockset.Ref.CDerOn Sg E Ax R) L (h.ssubst (.fix s u)) M) :
    TypedEq (Lockset.Ref.CDerOn Sg E Ax R) b L (.fix s t) (h.ssubst (.fix s u)) M := by
  have ds := erase H d.exit
  have dt := erase H d.old
  have dx := Lockset.Ref.CDerOn.fix D.fix ds dt
  have dp := (projected d.pure (erase H d.project).toCDer).toHistorical
  have C : Composites Sg E Ax R (L.set Fx.none) (M.set Fx.none) (M'.set Fx.none) h π
      (.fix s t) (.fix s u) :=
    ⟨erase H d.back.left, dp.ssubstOn_lab_of_noRoInv H inc id id dx, erase H target⟩
  have eq := derive D (allowSet allow) d.pure ds dt (erase H d.new) (erase H d.enter)
    (dp.mono inc) C
    (.effLab eff d.back.eq (LTyR.set_set _ _ _).symm (LTyR.set_set _ _ _).symm)
    (.effLab eff d.round (LTyR.set_set (.prod K M) _ _).symm (LTyR.set_set _ _ _).symm)
  exact ⟨endpoint dx, target, .effLab eff eq (LTyR.set_set _ _ _) (LTyR.set_set _ _ _)⟩

open RunOrder.Ref (CDerOn) in
theorem simulateRun (H : RunOrder.Ref.StoupRules Sg E Ax R) (D : Steps R b)
    (inc : ∀ b c, PureRules b c → R b c) (eff : R b .effLab)
    (allow : R b .fixUnif ∨ R b .fixUnifN ∧ π.KeepsNames M')
    (d : MapBack (RunOrder.Ref.CDerOn Sg E Ax R) b L K M M' s t u h π)
    (target : Endpoint (RunOrder.Ref.CDerOn Sg E Ax R) L (h.ssubst (.fix s u)) M) :
    TypedEq (RunOrder.Ref.CDerOn Sg E Ax R) b L (.fix s t) (h.ssubst (.fix s u)) M := by
  have ds := eraseRun H d.exit
  have dt := eraseRun H d.old
  have du := eraseRun H d.new
  have dx := CDerOn.fix D.fix ds dt
  have dy := CDerOn.fix D.fix ds du
  have dh := eraseRun H d.enter
  have dp := projected d.pure (eraseRun H d.project).toCDer.toHistorical
  have proj := dp.ssubstOn_lab_of_noRoInv H inc id id dx
  have round := CDerOn.effLab eff d.round (LTyR.set_set (.prod K M) .none .none).symm
    (LTyR.set_set M' .none .none).symm
  have loop : RunOrder.Ref.CDerOn Sg E Ax R
      (.eqLab b (L.set Fx.none) (.fix s u) (π.ssubst (.fix s t)) (M'.set Fx.none)) := by
    rcases allowSet allow with a | ⟨a, names⟩
    · exact .fixUnif a d.pure ds du dt (dp.mono inc) round
    · exact .fixUnifN a d.pure names ds du dt (dp.mono inc) round
  -- Keep the binding of h explicit. Never insert the old loop into h[π].
  have pair := CDerOn.sletLab D.slet .part (dp.mono inc) dh
  have back := CDerOn.transLab D.trans (.stoupBetaLab D.beta pair (eraseRun H d.back.left))
    (.effLab eff d.back.eq (LTyR.set_set M _ _).symm (LTyR.set_set M _ _).symm)
  have left := CDerOn.congSletLab D.cong (.reflLab D.refl dx) back
  have unit := CDerOn.stoupBetaLab D.beta (.sletLab D.slet .part dx (.stoup D.stoup .part)) dx
  have nest := CDerOn.stoupBetaLab D.beta (.sletLab D.slet .part dx pair) (.sletLab D.slet .part proj dh)
  have right := CDerOn.congSletLab D.cong loop (.reflLab D.refl dh)
  have last := CDerOn.stoupBetaLab D.beta (.sletLab D.slet .part dy dh) (eraseRun H target)
  have eq := CDerOn.transLab D.trans (.symmLab D.symm (.transLab D.trans left unit))
    (.transLab D.trans nest (.transLab D.trans (.symmLab D.symm right) last))
  exact ⟨endpoint dx, target, .effLab eff eq (LTyR.set_set _ _ _) (LTyR.set_set _ _ _)⟩

end SSA.LoopRetraction.Proofs
