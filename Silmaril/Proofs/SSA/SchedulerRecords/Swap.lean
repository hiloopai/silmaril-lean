module

public import Silmaril.SSA.SchedulerRecords.Limits.Defs
public import Silmaril.SSA.RuleCorrespondence.HeapRules
import Silmaril.SSA.RuleCorrespondence.Derived
import Silmaril.SSA.HandlerChains.Thms

/-! Independent proofs for Neel Krishnaswami's base equations in *ssa-v2*.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/comparisons/scheduler-records.md`. -/

public section
namespace SSA.SchedulerRecords.Limits.Proofs
open SSA.Std Ref BasePreservation.Escape ReturningRecords.Scheduler RuleCorrespondence SepAlg
local notation "I" => model ℕ
local notation "H" => Der (baseSpecs ℕ) (HeapTypicality.effects ℕ)

private theorem ask {Γ : Ctx sig} {r : RTm I (Bit :: Γ) Exit .reg}
    (e : Proven (.reg .tot (exit ℕ (Bit :: Γ)) r .top Fx.none)) :
    Proven (.reg .tot (exit ℕ Γ) (.op .ch .unit r) .top Fx.none) := by
  have d := Der.op (Sg := specs ℕ) (𝓔 := HeapTypicality.effects ℕ)
    (f := .ch) (L := exit ℕ Γ) (F := .top) (ε := Fx.none) .unit .unit (e.conseq (fun _ _ _ => trivial))
  exact (d.conseq (P' := .top) (fun _ w _ =>
    ⟨emp, w, rfl, trivial, join_comm (join_emp w)⟩)).subEffectReg (Fx.le_none _)

private theorem typed_body (last : Bool) :
    Proven (.reg .tot (exit ℕ [Addr]) (.op .ch .unit (.op .ch .unit (pick last))) .top Fx.none) :=
  ask (ask (.conseq (.app .stoup _ (Fx.le_none _)) (fun _ _ _ => trivial)))

theorem ordered_total (last : Bool) :
    Proven (.lab .tot (exit ℕ []) (asks (pick last)) allInputs) :=
  .lam (L := exit ℕ []) (typed_body last)

theorem swap : H (.eqLab (exit ℕ []) (asks (pick false)) (asks (pick true)) allInputs) := by
  have d := HeapRule.commute (P := .top) .ch .ch .unit .unit .unit .unit (pick false)
    (fun _ w _ => ⟨emp, w, ⟨emp, emp, rfl, rfl, join_emp emp⟩, trivial, join_comm (join_emp w)⟩)
  have e : (pick false).ren Ren.swap = pick true := by
    dsimp [pick, RTm.ren, Tm.ren, Ren.swap]
    simp
  rw [e] at d
  exact Der.congLam (derive d (HandlerChains.extend (baseSpecs ℕ) (typed_body false))
    (HandlerChains.extend (baseSpecs ℕ) (typed_body true)))

theorem ordered_failure (b c : Bool) (h : b ≠ c) :
    ¬ AgreeLab (bindReplies b c (pick false)) (bindReplies b c (pick true)) allInputs := by
  intro eq
  have e := eq () 6 emp trivial _ emp (join_emp emp)
  dsimp [bindReplies, pick, RTm.den] at e
  simp only [Machine.out_ret] at e
  have z := Option.some.inj (Set.singleton_injective (Option.some.inj e))
  have a := (Prod.mk.inj (Nom.Res.eq_of_mk_eq_mk_empty z).1).1
  cases b <;> cases c <;> dsimp [bit] at * <;> simp_all [Model.val] <;> cases a

end SSA.SchedulerRecords.Limits.Proofs
