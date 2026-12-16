module

public import Silmaril.Proofs.SSA.BasePreservation.LoopNaturality.Failures

/-! At a jump to an immediate exit, the selected entry must pass
the domain test, possibly on a subheap. -/

public section

namespace SSA.BasePreservation.LoopNaturality.Proofs

open Nom Ref SSA.Std Escape SepAlg
open Invariant (loc finish)
open FixBeta.Read (exit body out input)
open BaseStructure.Read (Admits admits_wk)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l j k : sig.LTy}

private def Calls : Site.J N → Prop
  | @Judg.reg _ _ _ _ _ _ _ _ _ Γ l _ r P _ =>
      ∀ {A} (s : RTm (model N) Γ l (.lab (.arr A))) v, r = .app (direct s) v →
        ∀ γ w, w ∈ P.sat γ → ∃ D ⊆ w.dom, Admits s γ ((model N).val v γ) D
  | _ => True

private theorem check {z : Site.J N} (h : Proven z) : Calls z := by
  induction h
  all_goals try exact trivial
  all_goals try assumption
  all_goals intro A s v e γ w hw
  case app d _ _ _ =>
    cases e
    exact ⟨_, Finset.Subset.refl _, BaseStructure.Read.necessary (strip d) γ _ w hw⟩
  case conseq he ih => exact ih s v e γ w (he γ hw)
  case or ih ik => exact hw.elim (ih s v e γ w) (ik s v e γ w)
  case bot => exact hw.elim
  case frameReg ih | roInv ih =>
    obtain ⟨p, _, hp, _, hj⟩ := hw
    obtain ⟨D, hD, hr⟩ := ih s v e γ p (by first | exact hp | exact hp.1)
    rw [Heap.join_dom hj]
    exact ⟨D, hD.trans Finset.subset_union_left, hr⟩
  case exReg ih =>
    obtain ⟨b, hb⟩ := hw
    obtain ⟨D, hD, hr⟩ := ih s.wk v.wk (by rw [e]; rfl) (γ, b) w hb
    simp only [Tm.wk, Model.val_ren, (model N).renEnv_wk γ b] at hr
    exact ⟨D, hD, (admits_wk s γ b _ D).mp hr⟩
  all_goals cases e

theorem direct_tree (s : RTm (model N) Γ l (.lab k)) (γ : (model N).env Γ) :
    (direct s).den γ = s.den γ := by
  rw [direct, RTm.den_fix_beta]
  rfl

theorem inside_tree (s : RTm (model N) Γ l (.lab j)) (u : RTm (model N) Γ j (.lab k)) (γ : (model N).env Γ) :
    (inside s u).den γ = (RTm.fix s (u.ssubst (.fst .stoup))).den γ := by
  rw [← tree, direct_tree, FixBeta.bind_tree, RTm.den_slet_beta]

theorem read_thread (N : Type) [DecidableEq N] [Infinite N] (left : Bool) :
    let r := RTm.app (direct ((see N).ssubst (exit N))) .unit
    let s := RTm.app (inside (exit N) (see N)) .unit
    r.Thr ∧ s.Thr ∧
      Proven (.reg .part (out N) (Parallel.beside left s) (Invariant.cell N) Fx.none) ∧
      ∀ m ε, ¬ Proven (.reg m (out N) (Parallel.beside left r) (Invariant.cell N) ε) := by
  intro r s
  have b : s.Thr := by
    intro γ
    change Machine.Acts _ ((inside (exit N) (see N)).den γ ())
    rw [inside_tree]
    exact (FixBeta.Read.thread N left).1 γ
  have a : r.Thr := by
    intro γ
    change Machine.Acts _ ((direct ((see N).ssubst (exit N))).den γ ())
    rw [tree]
    exact b γ
  have d : Proven (.reg .part (out N) s (Invariant.cell N) Fx.none) :=
    .app (.forgetLab read_right) .unit (Fx.le_refl _)
  refine ⟨a, b, (Parallel.beside_iff left b).mpr d, ?_⟩
  intro m ε h
  obtain ⟨x⟩ := Infinite.nonempty N
  obtain ⟨D, hD, bad⟩ := check (Parallel.project left h) _ _ rfl ((), x) (Heap.single x (.num 0))
    (by simp only [Invariant.cell, pt, Set.mem_ofPred_eq, val_numT, Model.val, Model.var])
  exact impossible x hD bad

end SSA.BasePreservation.LoopNaturality.Proofs
