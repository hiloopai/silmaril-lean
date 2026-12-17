module

public import Silmaril.SSA.KrishnaswamiUnifFalse.Thms

/-!
Independent Silmaril test of [Neel Krishnaswami's concurrent calculus](../../../NOTICES/KrishnaswamiSSA/README.md).
The simulation sends a location to the unit exit. Both loops take the left branch.
-/

@[expose] public section

namespace SSA.UnifFalseClient

open Designated Designated.Ref Designated.SC Designated.SC.Std
open Nom SepAlg
open scoped Pointwise ProdAlg
open SSA.Std (sigD16)
open Vff77e904.SC.Std (eff)

noncomputable section

abbrev T := thr ℕ
local instance : SepAlg (Part ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
local instance : SepAlg (LPart ℕ (Heap ℕ) T.Fml) := NomSepAlg.toSepAlg ℕ
abbrev D := V029ee33c.Ref.CDerOn (specs ℕ).lift (eff ℕ) (ax ℕ)

/-- Enable unrestricted uniformity and both forms of effect transfer only at false. -/
def R (b : Bool) (c : V029ee33c.Ref.CRule) : Prop :=
  c ≠ .acquire1 ∧ (b = false ∨ (c ≠ .eqEffectReg ∧ c ≠ .eqEffectLab ∧ c ≠ .fixUnif))

theorem permissions : R false .fixUnif ∧ ¬ R true .fixUnif ∧
    R false .eqEffectReg ∧ R false .eqEffectLab ∧ R false .roInvTot ∧ R true .fixUnifN := by
  unfold R
  decide

abbrev U : sigD16.LTy := .arr .unit
abbrev N : sigD16.LTy := .arr (.base SSA.Std.SBase.loc)
abbrev K {Γ : Ctx sigD16} : LTyR T.parts Γ U := .arr .unit .top Fx.one
abbrev M {Γ : Ctx sigD16} : LTyR T.parts Γ N :=
  LTyR.arr (I := T.parts) (.base SSA.Std.SBase.loc) .top Fx.one

abbrev erase : CTm T [] .nil U (.lab N) := .lam (.app .stoup .unit)
abbrev step : CTm T [] .nil (.prod U N) (.lab N) := .lam (.app (.fst .stoup) .unit)
abbrev retUnit : CTm T [] .nil (.prod U U) (.lab U) := .fst .stoup
abbrev loops : CEqJ T := .lab K (.fix .stoup step) (erase.ssubst (.fix .stoup retUnit)) M

private theorem here {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    (L : LTyR T.parts Γ l) : D R (.lab (ξ := ξ) .part L .stoup L) :=
  .stoup (by unfold R; decide) .part

private theorem left {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    (L : LTyR T.parts Γ l) : D R (.lab (ξ := ξ) .part (.prod K L) (.fst .stoup) K) :=
  .fst (by unfold R; decide) .part (here (.prod K L))

private theorem constant {Γ : Ctx sigD16} {ξ : Comp Γ} {l : sigD16.LTy}
    {L : LTyR T.parts Γ l} {t : CTm T ((.base SSA.Std.SBase.loc) :: Γ) ξ.c l (.lab U)}
    (h : D R (.lab .part L.wk t K)) :
    D R (.lab .part L (.lam (.app t .unit)) M) :=
  V029ee33c.Ref.CDerOn.lam (𝓔 := eff ℕ) (rules := R) (by unfold R; decide) .part
    (ε := Fx.one) (.app (by unfold R; decide) .part h .unit (Fx.le_refl _))

private theorem round (b : Bool) :
    D R (.eqLab b (.prod K K)
      (step.ssubst (.pair (.fst .stoup) (erase.ssubst (.snd .stoup)))) (erase.ssubst retUnit) M) := by
  apply V029ee33c.Ref.CDerOn.congLam (by unfold R; simp) Fx.one
  refine V029ee33c.Ref.CDerOn.congApp (φ := Fx.one) (P := .top) (by unfold R; simp) ?_ .unit
  refine .andBeta1 (by unfold R; simp) ?_ (left K)
  exact .fst (by unfold R; decide) .part
    (.pair (by unfold R; decide) .part (left K)
      (constant (.snd (by unfold R; decide) .part (here (.prod K K)))))

/-- The outer constructor uses unrestricted uniformity. Both rounds are typable,
and projection of a pair proves commutation. -/
theorem loopEqFalse : D R (Vff77e904.Ref.CEqJ.judg false loops) :=
  V029ee33c.Ref.CDerOn.fixUnif (h := erase) (t := step) (t' := retUnit)
    (by unfold R; decide) (.lam (.app .unit .stoup)) (here K)
    (constant (left M)) (left K) (constant (here K)) (round false)

/-- The resource assertion has a witness at a location absent from the output. -/
theorem dropsName : ¬ erase.KeepsNames M := by
  intro h
  have hn := h () 3 () (emp, Obs.obs ⊤ ∅) trivial rfl
  change supp (𝔸 := ℕ) (3 : ℕ) ⊆ supp () ∪ supp () ∪ supp (emp : Part ℕ (Heap ℕ) T.Fml) at hn
  simp [supp_name, supp_unit, NomSepAlg.supp_emp] at hn

private theorem typeViaFalse : D R (.lab .part K (.fix .stoup step) M) :=
  .eqEffectLab (b' := false) (by unfold R; decide) .part
    (.fix (by unfold R; decide) (here K) (constant (left M))) rfl loopEqFalse
    (constant (.fix (by unfold R; decide) (here K) (left K)))

/-- A false equation may enter the typing premise of a true equation. -/
theorem mixedFlags : D R (.eqLab true K (.fix .stoup step) (.fix .stoup step) M) :=
  .reflLab (by unfold R; decide) typeViaFalse

/-- Both closed loops actually return. -/
theorem bothReturn (x : ℕ) :
    (CTm.fix .stoup step).den () x = Tree.ret () ∧
      (erase.ssubst (.fix .stoup retUnit)).den () x = Tree.ret () := by
  constructor
  · change Tree.bind (Tree.dagger (step.den ()) x) Tree.ret = _
    rw [Tree.bind_ret, Tree.dagger_fix, show step.den () x = Tree.ret (.inl ()) from rfl,
      Tree.ret_bind]
    rfl
  · rw [CTm.den_ssubst_lab, show erase.den () x = Tree.ret () from rfl, Tree.ret_bind]
    change Tree.bind (Tree.dagger (retUnit.den ()) ()) Tree.ret = _
    rw [Tree.bind_ret, Tree.dagger_fix, show retUnit.den () () = Tree.ret (.inl ()) from rfl,
      Tree.ret_bind]
    rfl

private theorem noAcquire (b : Bool) : ¬ R b .acquire1 := fun h => h.1 rfl

private theorem noTransfer : ¬ R true .eqEffectReg ∧ ¬ R true .eqEffectLab := by
  unfold R
  decide

private theorem onlyTrue : R true .fixUnif → (poolEqRuns ℕ).Unif :=
  fun h => (permissions.2.1 h).elim

/-- The old premise for R asks for full uniformity because the rule is enabled at false. -/
theorem oldPremise : (∀ b, R b .fixUnif → (poolEqRuns ℕ).Unif) ↔ (poolEqRuns ℕ).Unif :=
  ⟨fun hu => hu false permissions.1, fun hu _ _ => hu⟩

/-- The rule-set theorem applies without a pool-uniformity hypothesis. -/
theorem falseRuns : loops.HoldsRuns (poolEqRuns ℕ) :=
  Vc89fc0e2.SC.Std.CEq.holdsRuns_std_false noAcquire noTransfer loopEqFalse

/-- In the joint induction, a false equation can supply the typing for a true one. -/
theorem mixedRuns : CEqLabRuns (poolEqRuns ℕ) K (.fix .stoup step) (.fix .stoup step) M :=
  Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue onlyTrue noAcquire noTransfer mixedFlags

/-- A total typing still gets guarded hereditary validity and the order effect. -/
theorem totalUnit :
    (V5f8fd950.Ref.scTotCl T).ValidLab (Γ := []) (ξ := .nil) K .stoup K ∧
    V4b3f8f5b.SC.CEffLabR (Γ := []) (ξ := .nil) K .stoup K := by
  have h : D R (.lab (Γ := []) (ξ := .nil) .tot K .stoup K) :=
    .stoup (by unfold R; decide) .tot
  exact Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue onlyTrue noAcquire noTransfer h

private theorem valid {l k : sigD16.LTy} {L : LTyR T.parts [] l} {A : LTyR T.parts [] k}
    {t : CTm T [] .nil l (.lab k)} (h : D R (.lab .part L t A)) : CValidLab L t A :=
  CEqLab.left (V029ee33c.SC.Std.CEq.sound_std_teq (j := .lab L t t A) noAcquire noTransfer
    (.reflLab (by unfold R; decide) h))

/-- Interpret only the premises at thread equality and use the unflagged semantic rule. -/
theorem directRuns : loops.HoldsRuns (poolEqRuns ℕ) :=
  Vc89fc0e2.SC.Std.CEqLab.fixUnif_teq_runs (h := erase) (t := step) (t' := retUnit)
    (.lam (.app .unit .stoup)) (valid (here K)) (valid (constant (left M))) (valid (left K))
    (valid (constant (here K)))
    (V029ee33c.SC.Std.CEq.sound_std_teq (j := .lab (.prod K K) _ _ M) noAcquire noTransfer
      (round false))

/-- Permit the unrestricted rule at both flags. -/
def both (b : Bool) (c : V029ee33c.Ref.CRule) : Prop := R b c ∨ c = .fixUnif

/-- Once the rule is enabled at true, even the weaker premise asks for full uniformity. -/
theorem truePremise : (both true .fixUnif → (poolEqRuns ℕ).Unif) ↔ (poolEqRuns ℕ).Unif :=
  ⟨fun hu => hu (.inr rfl), fun hu _ => hu⟩

private theorem lift {j : Vff77e904.Ref.CJudg T (eff ℕ)} (h : D R j) : D both j :=
  h.mono fun _ _ hc => .inl hc

theorem loopEqTrue : D both (Vff77e904.Ref.CEqJ.judg true loops) :=
  V029ee33c.Ref.CDerOn.fixUnif (h := erase) (t := step) (t' := retUnit)
    (.inr rfl) (.lam (.app .unit .stoup)) (lift (here K)) (lift (constant (left M)))
    (lift (left K)) (lift (constant (here K))) (lift (round true))

/-- Even if the rules allow unrestricted uniformity at true, their false derivations
still use the threadwise theorem. A true derivation does not fit that argument. -/
theorem bothFalse : loops.HoldsRuns (poolEqRuns ℕ) := by
  have na : ∀ b, ¬ both b .acquire1 := by simp [both, R]
  have ne : ¬ both true .eqEffectReg ∧ ¬ both true .eqEffectLab := by unfold both R; decide
  fail_if_success exact Vc89fc0e2.SC.Std.CEq.holdsRuns_std_false na ne loopEqTrue
  exact Vc89fc0e2.SC.Std.CEq.holdsRuns_std_false na ne (lift loopEqFalse)

/-- Apply the previous and new soundness statements to the very same derivation. -/
theorem oldTrue (hu : (poolEqRuns ℕ).Unif) : loops.HoldsRuns (poolEqRuns ℕ) :=
  V029ee33c.SC.Std.CDerOn.sound_std (fun _ _ => hu) loopEqTrue

theorem newTrue (hu : (poolEqRuns ℕ).Unif) : loops.HoldsRuns (poolEqRuns ℕ) :=
  Vc89fc0e2.SC.Std.CDerOn.sound_std_unifTrue (R := both) (fun _ => hu)
    (by simp [both, R]) (by unfold both R; decide) loopEqTrue

/-- Denying acquire only at false cannot supply the first rule restriction.
Denying only one kind of transfer cannot supply the second. -/
theorem incompleteRestrictions :
    ¬ (∀ b, ¬ (R b .acquire1 ∨ b = true)) ∧
    (∀ c : V029ee33c.Ref.CRule, c = .eqEffectReg ∨ c = .eqEffectLab →
      ¬ (¬ (R true .eqEffectReg ∨ c = .eqEffectReg) ∧
         ¬ (R true .eqEffectLab ∨ c = .eqEffectLab))) :=
  ⟨fun h => h true (.inr rfl),
    fun _ hc h => hc.elim (fun e => h.1 (.inr e)) (fun e => h.2 (.inr e))⟩

end
end SSA.UnifFalseClient
