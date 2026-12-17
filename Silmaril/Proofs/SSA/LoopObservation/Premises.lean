module

public import Silmaril.SSA.LoopObservation.Example.Defs
public import Silmaril.SSA.LoopObservation.Projection.Thms
import Silmaril.SSA.LoopRetraction.Thms

/-! # Deriving the two premises of Krishnaswami's loop retraction -/

public section

noncomputable section

namespace SSA.LoopRetraction.Observation.Example.Proofs

open Designated Designated.Ref Designated.SC.Std SepAlg
open SSA.Std (sigD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Sg : Specified.Ref.OpSpecs (thr A)} {Ax : CAx (thr A)}

private abbrev G : Ctx sigD16 := [.unit]

private abbrev D (Sg : Specified.Ref.OpSpecs (thr A)) (Ax : CAx (thr A)) :=
  RunOrder.Ref.CDerOn Sg (eff A) Ax Rules

private def jump (A : Type) [DecidableEq A] [Infinite A] : CTm (thr A) G (Comp.c .nil) U .reg :=
  .app .stoup (.var .z)

private def enter (A : Type) [DecidableEq A] [Infinite A] : CTm (thr A) G (Comp.c .nil) U .reg :=
  .observe .unit (cell A Set.univ) (jump A).wkG

private theorem functional (V : Set ℕ) (γ : (model A).env G) :
    ((cell A V (Γ := .unit :: G)).fam γ).Functional := by
  intro _ _ _ _ _ x y _ _ _ _
  cases x; cases y; rfl

private theorem covers {V : Set ℕ} (hz : 0 ∈ V) :
    (pre A (Γ := G)).Entails
      ((liftA (thr A) ((cell A V (Γ := .unit :: G)).subst .unit)).star .emp) := by
  rintro γ p ⟨⟨a, n, hn, he⟩, hp⟩
  obtain rfl := Set.mem_singleton_iff.mp hn
  exact ⟨p, emp, ⟨⟨a, 0, hz, he⟩, hp⟩, rfl, join_emp p⟩

private theorem typedJump : D Sg Ax (.reg .tot (M A).wk (jump A) (pre A) Fx.one) := by
  have st : D Sg Ax (.lab (ξ := Comp.c .nil) .tot (M A).wk .stoup ((M A).wk (A := .unit))) :=
    .stoup trivial .tot
  have d := RunOrder.Ref.CDerOn.app (𝓔 := eff A) (ε := Fx.one) trivial .tot st (.var .z) (Fx.le_refl _)
  exact .conseq trivial .tot d (fun _ _ hp => hp)

private theorem combine : (eff A).le (pre A (Γ := G)) (Fx.one.both Fx.one) Fx.one :=
  Fx.le_both (Fx.le_refl _) (Fx.le_refl _)

private theorem broad : D Sg Ax (.reg .tot (L A).wk (enter A) (pre A) Fx.one) := by
  refine .subEffectReg trivial .tot ?_ combine
  refine .conseq trivial .tot ?_ (covers (Set.mem_univ 0))
  refine .observe (𝓔 := eff A) trivial .tot (ε := Fx.one) .unit (fun γ _ => functional _ γ)
    (fun _ _ => trivial) ?_
  let l : LTyR (thr A).parts (.unit :: G) U := (L A).wk.wk
  have st : D Sg Ax (.lab (ξ := Comp.g (Comp.c .nil)) .tot l .stoup l) := .stoup trivial .tot
  have d := RunOrder.Ref.CDerOn.app (𝓔 := eff A) (ε := Fx.one) trivial .tot st (.var .z) (Fx.le_refl _)
  exact .conseq trivial .tot d (fun _ _ _ => trivial)

private theorem typedEnter : D Sg Ax (.reg .tot (M A).wk (enter A) (pre A) Fx.one) := by
  have d := RunOrder.Ref.CDerOn.roInv trivial .tot (broad (Sg := Sg) (Ax := Ax))
    trivial (pre A) .emp (fun h => by cases h) Fx.one
  refine .subEffectReg trivial .tot ?_ combine
  refine .narrowReg trivial .tot (.conseq trivial .tot d (fun _ p hp => ⟨p, emp, ⟨hp, hp⟩, rfl, join_emp p⟩))
    (.arr ?_ (Fx.one_le _))
  rintro _ w ⟨p, _, ⟨_, hp⟩, rfl, j⟩
  obtain rfl := join_func j (join_emp p)
  exact hp

private theorem back (b : Bool) :
    D Sg Ax (.eqLab b (M A) ((h A).ssubst (π A)) .stoup (M A)) := by
  have hj := RunOrder.Ref.CDerOn.forgetReg trivial (typedJump (Sg := Sg) (Ax := Ax))
  have he := RunOrder.Ref.CDerOn.forgetReg trivial (typedEnter (Sg := Sg) (Ax := Ax))
  have eq : D Sg Ax (.eqReg b (M A).wk (enter A) (jump A) (pre A)) :=
    .law trivial (Ty := fun _ => False) (.observeDiscard _ _) (fun _ hn => hn.elim) he hj
  have d : D Sg Ax (.lab .part (M A) (.lam (jump A)) (M A)) := .lam (𝓔 := eff A) trivial .part hj
  have eta : D Sg Ax (.eqLab b (M A) (.lam (jump A)) .stoup (M A)) :=
    .arrEta (t := π A) trivial d (.stoup trivial .part)
  exact .transLab trivial (.congLam trivial Fx.one eq) eta

private abbrev J (A : Type) [DecidableEq A] [Infinite A] := LTyR.prod (L A) (M A)
private abbrev H : Comp (.unit :: G) := (Comp.c .nil).g

private theorem bodyAt {w : CTm (thr A) (.unit :: G) H (.prod U U) (.lab (.prod U U))}
    (st : D Sg Ax (.lab .tot (J A).wk.wk w (J A).wk.wk)) :
    D Sg Ax (.lab .tot (J A) (.lam (.observe .unit (cell A {0}) (.app (.fst w) (.var .z)))) (M A)) := by
  refine .lam (𝓔 := eff A) (ε := Fx.one) trivial .tot ?_
  refine .subEffectReg trivial .tot ?_ combine
  refine .conseq trivial .tot ?_ (covers (Set.mem_singleton 0))
  refine .observe (𝓔 := eff A) (ε := Fx.one) trivial .tot .unit (fun γ _ => functional _ γ)
    (fun _ _ => trivial) ?_
  have d := RunOrder.Ref.CDerOn.app (𝓔 := eff A) (ε := Fx.one) trivial .tot
    (.fst trivial .tot st) (.var .z) (Fx.le_refl _)
  exact .conseq trivial .tot d (fun _ _ _ => trivial)

private theorem round (b : Bool) : D Sg Ax (.eqLab b (J A)
    ((t A).ssubst (.pair (.fst .stoup) ((π A).ssubst (.snd .stoup)))) ((π A).ssubst (t A)) (M A)) := by
  have st : D Sg Ax (.lab (ξ := H) .part (J A).wk.wk .stoup (J A).wk.wk) := .stoup trivial .part
  have f := RunOrder.Ref.CDerOn.fst trivial .part st
  have both := RunOrder.Ref.CDerOn.pair trivial .part f (.snd trivial .part st)
  have eq := RunOrder.Ref.CDerOn.andBeta1 (b := b) trivial (.fst trivial .part both) f
  have args := RunOrder.Ref.CDerOn.congApp trivial eq (.var .z)
  refine .congLam trivial Fx.one ?_
  refine .eqConseq trivial ?_ (covers (Set.mem_singleton 0))
  refine .congObserve trivial .unit (fun γ _ => functional _ γ) (fun _ _ => trivial) ?_
  exact .eqConseq trivial args (fun _ _ _ => trivial)

theorem premisesRun (b : Bool) : Premises A (RunOrder.Ref.CDerOn Sg (eff A) Ax Rules) b := by
  have de : D Sg Ax (.lab .tot (M A) (h A) (M A)) :=
    .lam (𝓔 := eff A) trivial .tot typedEnter
  have st : D Sg Ax (.lab (ξ := H) .tot (J A).wk.wk .stoup (J A).wk.wk) := .stoup trivial .tot
  have body : D Sg Ax (.lab .tot (J A) (t A) (M A)) := bodyAt st
  refine ⟨.stoup trivial .tot, body, de, .stoup trivial .tot, .stoup, ?_, back b,
    bodyAt (.pair trivial .tot (.fst trivial .tot st) (.snd trivial .tot st)), round b,
    .forgetLab trivial de, .fix trivial (.stoup trivial .part) (.forgetLab trivial body)⟩
  intro γ x y q _ _
  cases x; cases y
  exact Finset.subset_union_right.trans Finset.subset_union_left

theorem premises (b : Bool) : Premises A (Lockset.Ref.CDerOn Sg (eff A) Ax Rules) b := by
  obtain ⟨ex, bt, dh, dp, pure, names, back, typed, sq, hr, dx⟩ := premisesRun (Sg := Sg) (Ax := Ax) b
  exact ⟨ex.toHistorical, bt.toHistorical, dh.toHistorical, dp.toHistorical, pure, names,
    back.toHistorical, typed.toHistorical, sq.toHistorical, hr.toHistorical, dx.toHistorical⟩

private abbrev Full (Sg : Specified.Ref.OpSpecs (thr A)) (Ax : CAx (thr A)) :=
  RunOrder.Ref.CDerOn Sg (eff A) Ax (fun _ _ => True)

private theorem immediateTarget :
    Full Sg Ax (.lab .part (L A) ((h A).ssubst (immediate A)) (M A)) := by
  refine .lam (𝓔 := eff A) (ε := Fx.one) trivial .part ?_
  refine .subEffectReg trivial .part ?_ combine
  refine .conseq trivial .part ?_ (covers (Set.mem_univ 0))
  refine .observe (𝓔 := eff A) (ε := Fx.one) trivial .part .unit (fun γ _ => functional _ γ)
    (fun _ _ => trivial) ?_
  let l : LTyR (thr A).parts (.unit :: G) U := (L A).wk.wk
  have dx : Full Sg Ax (.lab (ξ := H) .part l (.fix .stoup (.fst .stoup)) l) :=
    .fix trivial (.stoup trivial .part) (.fst trivial .part (.stoup trivial .part))
  have d := RunOrder.Ref.CDerOn.app (𝓔 := eff A) (ε := Fx.one) trivial .part dx (.var .z) (Fx.le_refl _)
  exact .conseq trivial .part d (fun _ _ _ => trivial)

theorem success (closed : RunOrder.Ref.CLaw.SubstClosed (eff A) Ax) (b : Bool) :
    TypedEq (RunOrder.Ref.CDerOn Sg (eff A) Ax (fun _ _ => True)) b
      (L A) (immediate A) ((h A).ssubst (immediate A)) (M A) := by
  have p := premisesRun (Sg := Sg) (Ax := Ax) b
  have ds : Full Sg Ax (.lab .part (L A) (π A) (L A)) := .stoup trivial .part
  have dp : Full Sg Ax (.lab .part (M A) (π A) (M A)) := .stoup trivial .part
  have dh : Full Sg Ax (.lab .part (M A) (h A) (M A)) := p.backTyped.toCDer.toOn
  let t : CTm (thr A) [] .nil (.prod U U) (.lab U) := .fst .stoup
  have sub : SubD (L A) (M A) := .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  have st : Full Sg Ax (.lab (ξ := .nil) .part (J A) .stoup (J A)) := .stoup trivial .part
  have d := RunOrder.Ref.CDerOn.fst trivial .part st
  have both := RunOrder.Ref.CDerOn.pair trivial .part d (.snd trivial .part st)
  have dt : Full Sg Ax (.lab .part (J A) t (M A)) := .subLab trivial .part d sub
  have data : MapBack (Full Sg Ax) b (L A) (L A) (M A) (M A) (π A) t t (h A) (π A) :=
    ⟨.of_lab ds, .of_lab dt, .of_lab dt, .of_lab dh, .of_lab dp, p.pure,
      ⟨.of_lab dh, .of_lab dp, p.back.toCDer.toOn⟩,
      .eqSubLab trivial (.andBeta1 trivial (.fst trivial .part both) d) sub⟩
  exact (simulationRun_iff (.all closed) (.all b) (fun _ _ _ => trivial) trivial
    (.inr ⟨trivial, p.names⟩) data).2 (.of_lab immediateTarget)

end SSA.LoopRetraction.Observation.Example.Proofs
