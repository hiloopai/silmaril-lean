module

public import Silmaril.Proofs.SSA.SchedulerRecords.Tags
import Silmaril.SSA.HandlerChains.Examples.Thms
import Silmaril.SSA.ReturningRecords.Example.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Example.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler
open ReturningRecords.Example (Loc K loop direct)
open Silmaril.SSA.AssertionCompleteness (realize)
variable {Γ : Ctx sig}
local notation "I" => model ℕ
open SepAlg
open HandlerChains.Cells (guard leave put both Out)

private theorem guarded (P : Assn I (Loc :: Γ)) :
    Proven (.eqLab exits (.lam (guard P forward)) .stoup (.arr Loc P .none)) := by
  let T := P.wk (A := .unit)
  have ok : ∀ γ, (T.fam γ).Functional := fun _ _ _ _ _ _ _ _ _ _ _ _ => rfl
  have a : Proven (.reg .part exits.wk forward P Fx.none) :=
    .conseq (.app .stoup (.var .z) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have c : Proven (.reg .part exits.wk.wk forward.wk
      (((T.subst .unit).star .emp).wk.and (Assn.eqTop .unit)) Fx.none) :=
    .conseq (.app .stoup (.var (.s .z)) (Fx.le_refl _)) (fun _ _ _ => trivial)
  have obs := Der.observe (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ) (L := exits.wk)
    (P := T) (F := .emp) (ε := Fx.none) .unit ok c
  have d := obs.conseq (P' := P) (fun _ w h => ⟨w, emp, h, rfl, join_emp w⟩)
  have back : ((forward (Γ := Γ)).wk (A := .unit)).subst₁ .unit = forward := by
    dsimp [forward, RTm.wk, RTm.ren, RTm.subst₁, RTm.subst, Tm.ren, Tm.subst, Subst.cons, Subst.id, Ren.wk]
    simp
  have eq := Der.observeLaw (R := P) (P := T) .unit forward.wk ok (fun _ w h => ⟨w, emp, h, trivial, join_emp w⟩)
    d (back.symm ▸ a)
  rw [back] at eq
  have st : Proven (.lab .part exits .stoup (.arr Loc P .none)) :=
    .subLab .stoup (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  have ty : Proven (.lab .part exits (.lam forward) (.arr Loc P .none)) := .lam a
  have eta := Der.arrEta (t := .stoup) ty st
  exact (Der.congLam eq).transLab eta

private theorem edge (P : Assn I (Loc :: Γ)) (b c : Bool) (φ : Fx) :
    Proven (.eqLab exits (term b) (middle P c) (.arr Loc P φ)) := by
  let p := fun j => realize I (impl (Γ := Γ) b j)
  let q : Bool → RTm I Γ K (.lab K) := fun j =>
    if j then realize I (impl c true) else .lam (guard P forward)
  apply (install_iff (p := p) (q := q) (normalize b) (.refl _)).mpr
  refine assemble ?_
  rintro (_ | _)
  · exact (guarded P).symmLab.effEqLab rfl rfl
  · have e := ReturningRecords.Example.equation P
    cases b <;> cases c
    · exact e.left.reflLab.effEqLab rfl rfl
    · exact e.equation.effEqLab rfl rfl
    · exact e.equation.symmLab.effEqLab rfl rfl
    · exact e.right.reflLab.effEqLab rfl rfl

theorem cut (P : Assn I (Loc :: Γ)) (c : Bool) (φ : Fx) :
    Proven (.eqLab exits (term false) (middle P c) (.arr Loc P φ)) ∧
    Proven (.eqLab exits (middle P c) (term true) (.arr Loc P φ)) :=
  ⟨edge P false c φ, (edge P true c φ).symmLab⟩

/-- If this guard typed at the union we could reuse the guarded
middle in the earlier handler-chain problem, with unrestricted exits. -/
theorem no_reuse (n : ℕ) (b : Bool) (m : Mode) (φ : Fx) (X : LTyR I [] K) :
    ¬ Proven (.lab m X (middle (RecordBasis.Example.cell n) b) (.arr Loc both φ)) := by
  intro d
  have a := branches d false
  have h : Proven (.lab .part exits (.lam (guard (RecordBasis.Example.cell n) forward)) (.arr Loc both .none)) := by
    have t := a.thenLab .none
    simp only [BaseStructure.Standard.seq_none, LTyR.set_set] at t
    cases X
    exact t.narrowLab (L' := exits) (.arr (fun _ _ _ => trivial) (Fx.le_refl _))
  let U : LTyR I [] (.arr .unit) := .arr .unit .top .none
  have v : Proven (.reg .part U.wk.wk (leave (Γ := [.unit, Loc]))
      (HandlerChains.Cells.offered.star Assn.top.wk) Fx.none) :=
    .conseq (.app .stoup .unit (Fx.le_refl _)) (fun _ _ _ => trivial)
  have j : Proven (.lab .part U (.lam put) exits) :=
    .lam ((Der.inhale v).subEffectReg (Fx.le_none _))
  have tail : Proven (.reg .part Out.wk (leave (Γ := [.unit])) .top Fx.none) :=
    .conseq (.app .stoup .unit (Fx.le_none _)) (fun _ _ _ => trivial)
  have w : Proven (.lab .part Out (.lam leave) U) := .lam tail
  exact HandlerChains.Cells.no_reuse n Out .part .none ((w.sletLab j).sletLab h)

end SSA.SchedulerRecords.Example.Proofs
