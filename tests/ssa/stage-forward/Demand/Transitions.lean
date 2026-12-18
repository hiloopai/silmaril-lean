module

import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdEnvLem.Thms
import Silmaril.SSA.StageForward.Thms
import all tests.ssa.«stage-batch».Delayed
import all tests.ssa.«stage-batch».Heap
import all tests.ssa.«stage-batch».Threshold
import all tests.ssa.«stage-forward».Demand.Boundary
import all tests.ssa.«stage-forward».Demand.Trace
import all tests.ssa.«stage-forward».Heap
import all tests.ssa.«stage-link».Binding

/-! Guarded responses for the delayed observer on Neel Krishnaswami’s SC heap. -/

namespace SSA.Pool.StageForward.Client.Demand

open Nom SepAlg SSA.Ve2a996fe.SC.Pool
open SSA.Pool.StageLink.Binding (D Y S M Code R J J₀)
open SSA.V15c66f83.SC.Pool (cfg0 bigJoin_cfg0)
open StageBatch.Example (demand watch wait y result sent send collect repeated waitPart)
open scoped ProdAlg Pointwise
noncomputable section
local instance : SepAlg R := NomSepAlg.toSepAlg ℕ

private theorem resultStep {s : ℕ} {B N : Finset ℕ} {lb : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) Y} {ρ : C Y}
    (step : BStep M Std.Fml.sem result s B N lb ρ) : ρ = sent := by
  have key : s = 0 := by
    by_contra h
    have no : result.pool.val s = none := FMap.val_single_of_ne h _
    have bad {e} (val : result.pool.val s = some e) : False := by rw [no] at val; cases val
    cases step <;> exact bad (by assumption)
  subst s
  have val : result.pool.val 0 = some (Tree.ret y, emp) := FMap.val_single_self _ _
  have ne {a} {κ} {p : R} (hh : result.pool.val 0 = some (Tree.node a κ, p)) : False :=
    Tree.ret_ne_node _ _ _ (Prod.mk.inj (Option.some.inj (val.symm.trans hh))).1
  cases step with
  | ret hh =>
    obtain ⟨eq, rfl⟩ := Prod.mk.inj (Option.some.inj (val.symm.trans hh))
    obtain rfl := Tree.ret_inj eq
    rfl
  | node hh kind _ => cases kind <;> exact (ne hh).elim
  | base hh _ _ _ _ _ _ => exact (ne hh).elim
  | fork hh _ _ _ _ _ _ => exact (ne hh).elim
  | stop hh _ _ => exact (ne hh).elim
  | stopRest hh _ _ _ => exact (ne hh).elim

private theorem noThread : pending.pool = FMap.empty := by
  apply FMap.ext_val
  funext t
  change ((FMap.single 0 (Tree.ret (Sum.inl y : YN), emp)).erase 0).val t = none
  by_cases eq : t = 0
  · subst t; exact FMap.val_erase_self _ _
  · rw [FMap.val_erase_of_ne _ eq, FMap.val_single_of_ne eq]

private theorem noOut : cleared.out = FMap.empty := by
  apply FMap.ext_val
  funext t
  change ((FMap.empty.insert 0 ((Sum.inl y : YN), emp)).erase 0).val t = none
  by_cases eq : t = 0
  · subst t; exact FMap.val_erase_self _ _
  · rw [FMap.val_erase_of_ne _ eq, FMap.val_insert_of_ne _ eq]; rfl

private theorem stepOnly {r v : RealSt S demand ℕ} (hr : r = u₀ ∨ r = u₁ ∨ r = u₂)
    (hs : (sys M Std.Fml.sem P).step r v) : r = u₀ ∧ v = u₁ := by
  rcases hr with rfl | rfl | rfl
  · cases hs with
    | @mk _ _ _ _ t _ _ w fits step _ =>
      have key : t = 0 := Finset.mem_singleton.mp step.mem_pool
      subst t
      obtain ⟨_, rfl, rfl⟩ := step.ret_inv (FMap.val_single_self _ _)
      have hw : w = emp := fits.unique (fit _)
      subst w
      rw [show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty]
      exact ⟨rfl, rfl⟩
  all_goals
    cases hs with
    | mk _ step _ =>
      have h := step.mem_pool
      change _ ∈ pending.pool.dom at h
      rw [noThread] at h
      exact (Finset.notMem_empty _ h).elim

private theorem moveOnlyAux {z : C YN} {ρ : C Y} {v : RealSt S demand ℕ} {b : Bool}
    (state : (z = σ ∧ ρ = cfg0 S Y) ∨ (z = pending ∧ ρ = cfg0 S Y) ∨ (z = cleared ∧ ρ = result))
    (hm : (sys M Std.Fml.sem P).move (u z ρ wait) b v)
    (ok : v.2.2.1.out = FMap.empty) : u z ρ wait = u₁ ∧ b = false ∧ v = u₂ := by
  change (sys M Std.Fml.sem (watch.resume M Std.Fml.sem (Tree.go c) fun _ => False)).move
    (D, z, (ρ, emp, wait)) b v at hm
  have rest : ρ = cfg0 S Y ∨ ρ = result := state.elim (fun h => .inl h.2)
    (fun h => h.elim (fun h => .inl h.2) (fun h => .inr h.2))
  cases hm with
  | @mk _ _ dst _ q' B N lbl w fits act mv _ _ =>
    obtain ⟨ρ', g, q⟩ := q'
    rcases act with ⟨th, flag⟩ | ⟨_, cmp, env⟩
    · cases th with
      | thr _ h =>
        cases h with
        | mk step _ =>
          rcases rest with rfl | rfl
          · exact (StageBatch.Example.no_step step).elim
          · have eq := resultStep step
            rw [eq] at ok
            exact (failedGuards.1 ok).elim
      | @resume _ _ _ _ t val p tk _ _ prod =>
        obtain ⟨out, tok, _, endpt⟩ := mv.cont_inv
        rcases state with ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _⟩
        · cases out
        · have key : t = 0 := by
            by_contra h
            have no : pending.out.val t = none := FMap.val_insert_of_ne _ h _
            rw [no] at out
            cases out
          subst t
          have out' : pending.out.val 0 = some (.inl y, emp) := FMap.val_insert_self _ _ _
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (out.symm.trans out'))
          change tk = none at tok
          subst tk
          have hg : g = emp := by
            rw [resumed, waitPart] at prod
            exact prod.func StageBatch.Example.fits.prod
          have hw : w = emp := fits.unique pendingFit
          subst g; subst w; subst dst
          have hb : b = false := Bool.eq_false_of_not_eq_true flag
          rw [resumed, show supp (𝔸 := ℕ) (emp : R).1 = ∅ from supp_emp, Finset.union_empty, Finset.union_empty]
          exact ⟨rfl, hb, rfl⟩
        · rw [noOut] at out
          cases out
    · cases env with
      | take _ out _ _ _ => rcases rest with rfl | rfl <;> cases out
      | env h _ _ _ =>
        rw [StageBatch.Example.demand_label h] at cmp
        cases cmp with
        | cont _ _ _ no => exact no.elim

private theorem moveOnly {r v : RealSt S demand ℕ} {b : Bool}
    (hr : r = u₀ ∨ r = u₁ ∨ r = u₂) (hm : (sys M Std.Fml.sem P).move r b v)
    (ok : v.2.2.1.out = FMap.empty) : r = u₁ ∧ b = false ∧ v = u₂ := by
  rcases hr with rfl | rfl | rfl
  · exact moveOnlyAux (.inl ⟨rfl, rfl⟩) hm ok
  · exact moveOnlyAux (.inr (.inl ⟨rfl, rfl⟩)) hm ok
  · exact moveOnlyAux (.inr (.inr ⟨rfl, rfl⟩)) hm ok

/-- The round outbox stays empty. The other implications in the split
move guard have false antecedents on the unmarked quiet rest return. -/
theorem remainingGuards (θ : FinPerm ℕ) (bs : List (ℕ × ℕ)) (x : RestSt S demand) :
    let lb : MvLbl ℕ (Heap ℕ) (Std.Fml ℕ) YN := .quiet
    u₂.2.1.out = FMap.empty ∧ u₃.2.1.out = FMap.empty ∧
    (∀ l, ¬ BsEnv Std.Fml.sem watch u₂.2.2 ∅ ∅ l false u₃.2.2) ∧
    ¬ SSA.Ve4af7af9.SC.Pool.TakesOut bs x (θ • lb) ∧
    ∀ a p, lb ≠ .node (.stop a p) := by
  intro lb
  refine ⟨noOut, noOut, ?_, fun h => h, fun _ _ h => nomatch h⟩
  intro l env
  have bad {v : C Y × R × watch.Q} (h : BsEnv Std.Fml.sem watch (result, emp, wait) ∅ ∅ l false v) :
      v.1 = result := by
    cases h with
    | env => rfl
    | take _ h _ _ _ => cases h
  have same : sent = result := bad env
  have empty : sent.out = FMap.empty := by rw [same]; rfl
  exact failedGuards.1 empty

end
end SSA.Pool.StageForward.Client.Demand
