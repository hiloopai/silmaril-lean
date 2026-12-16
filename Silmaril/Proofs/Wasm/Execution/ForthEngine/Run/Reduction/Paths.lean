module

public import Silmaril.Proofs.Wasm.Execution.ForthEngine.Run.Reduction.Iteration
public import Silmaril.Wasm.Execution.ForthEngine.Run.Budget.Thms

/-! # Following a finite or infinite sequence of installed step calls -/

public section
namespace Silmaril.Wasm.Execution.ForthEngine.Run.Proofs

open Core Numerics
variable {H : Type} {P : Profile} {host : HostSemantics H}
variable {mi : ModuleInst} {idx : FuncIdx} {s t : Store H}
variable {k : Nat} {r : Result} {fuel : BitVec 32}

private theorem budgetPred {b : Option Nat} (eq : some fuel.toNat = b.map Nat.succ) :
    fuel ≠ 0 ∧ some (fuel - 1).toNat = b := by
  cases b with
  | none => cases eq
  | some b =>
    have hn : fuel.toNat = b + 1 := Option.some.inj eq
    have nz : fuel ≠ 0 := by rintro rfl; simp at hn
    exact ⟨nz, congrArg some (Nat.succ.inj ((fuel_pred nz).symm.trans hn))⟩

theorem runSteps (h : Executes (StepCall P host mi idx) (some fuel.toNat) k s t r) :
    ∃ f, Steps P host (runStart mi idx s fuel) ⟨t, f, r.toAdmin⟩ := by
  generalize eq : some fuel.toNat = b at h
  induction h generalizing fuel with
  | pause =>
    have : fuel = 0 := BitVec.eq_of_toNat_eq (Option.some.inj eq)
    subst fuel
    exact ⟨_, pause⟩
  | stop hc hs => exact runStop (budgetPred eq).1 hc hs
  | more hc _ ih =>
    obtain ⟨nz, pred⟩ := budgetPred eq
    obtain ⟨f, hf⟩ := ih pred
    exact ⟨f, (runMore nz hc).trans hf⟩

theorem driveSteps (h : Executes (StepCall P host mi idx) none k s t r) :
    ∃ f, Steps P host (driveStart mi idx s) ⟨t, f, r.toAdmin⟩ := by
  generalize eq : none = b at h
  induction h with
  | pause => cases eq
  | stop hc hs => exact driveStop hc hs
  | @more fuel _ _ _ _ _ hc _ ih =>
    cases fuel with
    | some _ => cases eq
    | none =>
      obtain ⟨f, hf⟩ := ih rfl
      obtain ⟨_, hs, ht⟩ := driveMore hc
      exact ⟨f, (ht.trans hf).head hs⟩

/-- Join positive-length segments to obtain one infinite Core trace. -/
theorem driveForever (h : InfiniteTrace (fun s t => StepCall P host mi idx s t (status 0)) s) :
    Diverges P host (driveStart mi idx s) := by
  let I c := ∃ t, Steps P host c (driveStart mi idx t) ∧
    InfiniteTrace (fun s t => StepCall P host mi idx s t (status 0)) t
  apply InfiniteTrace.coinduct I ?_ ⟨s, .refl, h⟩
  rintro _ ⟨u, path, trace⟩
  rcases path.cases_head with rfl | ⟨c, hs, ht⟩
  · obtain ⟨v, hc, hv⟩ := trace.unfold
    obtain ⟨c, hs, ht⟩ := driveMore hc
    exact ⟨c, hs, v, ht, hv⟩
  · exact ⟨c, hs, u, ht, trace⟩

end Silmaril.Wasm.Execution.ForthEngine.Run.Proofs
