module

public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms

/-!
# A fresh hidden name on every backedge

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Fresh

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

namespace Proofs

theorem onto : Onto erase M K := by
  intro γ y q _
  exact ⟨(0 : ℕ), trivial, rfl⟩

private theorem mapTy : Fixed ℕ (.lab .part K erase M) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  exact .app (.inr rfl) .part (.stoup (.inr rfl) .part) .unit (Fx.le_refl _)

theorem step : Fixed ℕ (.lab .part (.prod K M) source M) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkThen_ty (ξ := (Comp.all9BA []).c) (u := .app (.snd .stoup) (.var .z)) ?_
  have lab : Fixed ℕ (.lab (ξ := Comp.all9BA [tid, tid]) .part (Ref.LTyR.prod K M).wk.wk
      (.snd .stoup) M.wk.wk) := .snd (.inr rfl) .part (.stoup (.inr rfl) .part)
  exact Ref.CDerOn.app (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part lab (.var .z) (Fx.le_refl _)

private theorem middleTy : Fixed ℕ (.lab .part (.prod K K) middle K) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkSkip_ty (ξ := (Comp.all9BA []).c) ?_
  exact .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)

private abbrev unitPair := LTy.prod void void
private noncomputable abbrev ctx : Ctx sigD16 := [tid]
private noncomputable abbrev H := (Ref.LTyR.prod K K).wk (A := tid)
private noncomputable abbrev plain : CTm (thr ℕ) ctx (Comp.all9BA ctx) unitPair .reg :=
  .app (.snd .stoup) .unit
private noncomputable abbrev e : CTm (thr ℕ) [tid, tid] (Comp.all9BA [tid, tid]) unitPair (.lab key) :=
  .lam (.app (.snd .stoup) .unit)
private noncomputable abbrev pairMap := CTm.pair (.fst .stoup) e
private noncomputable abbrev jump := (CTm.snd pairMap).app (.var .z)

private theorem pt : Fixed ℕ (.reg .part H plain .top Fx.none) :=
  .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)

private theorem project (b : Bool) : Fixed ℕ (.eqReg b H.wk jump plain.wk .top) := by
  have te : Fixed ℕ (.lab .part H.wk e M.wk.wk) := by
    refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
    exact .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  have sel : Fixed ℕ (.lab .part H.wk (.snd pairMap) M.wk.wk) :=
    .snd (.inr rfl) .part (.pair (.inr rfl) .part (.fst (.inr rfl) .part (.stoup (.inr rfl) .part)) te)
  have ta : Fixed ℕ (.reg .part H.wk (.app e (.var .z)) .top Fx.none) :=
    .app (.inr rfl) .part te (.var .z) (Fx.le_refl _)
  have tr : Fixed ℕ (.reg .part (H.wk (A := tid)) plain.wk .top Fx.none) :=
    .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  exact .transReg (.inl (by decide))
    (.congApp (.inl (by decide)) (.andBeta2 (.inl (by decide)) sel te) (.var .z))
    (.arrBeta (.inl (by decide)) ta tr)

private theorem eraseID (b : Bool) :
    Fixed ℕ (.eqLab b (.prod K K) left (.lam (forkSkip plain)) M) :=
  .congLam (.inl (by decide)) Fx.none (forkThen_cong (ξ := Comp.all9BA ctx) (project b))

theorem inner : Fixed ℕ (.eqLab false (.prod K K) left via M) := by
  have m : Fixed ℕ (.lab .part H middle.wk K.wk) :=
    middleTy.wk (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => Ref.CLaw.substClosed ax_substClosed) tid
  have a : Fixed ℕ (.reg .part H (.app middle.wk .unit) .top Fx.none) :=
    .app (.inr rfl) .part m .unit (Fx.le_refl _)
  have b : Fixed ℕ (.eqReg false H (.app middle.wk .unit) (forkSkip plain) .top) := by
    have eq : middle.wk (A := tid) = .lam (forkSkip plain).wk := rfl
    rw [eq] at a ⊢
    have wk := Ref.CTm.wk_subst₁ (A := .unit) (forkSkip plain) .unit
    have d : Fixed ℕ (.reg .part H (((forkSkip plain).wk (A := .unit)).subst₁ .unit) .top Fx.none) := by
      rw [wk]; exact forkSkip_ty pt
    have beta := Ref.CDerOn.arrBeta (b := false) (.inr rfl) a d
    rwa [wk] at beta
  exact .transLab (.inr rfl) (eraseID false) (.congLam (.inr rfl) Fx.none (.symmReg (.inr rfl) b))

theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) :=
  .transLab (.inl (by decide)) (eraseID true) (.congLam (.inl (by decide)) Fx.none (forkSkip_eq pt))

theorem poolLoop : CEqLab (poolEq ℕ) K loopL loopR M :=
  feedback_via (s := exit) (t := source) (t' := target) (u := middle) onto (.lam (.app .unit .stoup))
    (.stoup (.inr rfl) .part) step middleTy mapTy inner square

end Proofs

end SSA.Designated.SC.Std.UniformReserve.Fresh
