module

public import Silmaril.SSA.CASWinners.Interval.Defs
import Silmaril.Proofs.SSA.CASWinners.Interval.History

/-! The view proof adapts Neel Krishnaswami's `RPoolStep.view_main_le`
to a surviving thread of the atomic machine, using `Atomic.viewGrows`
without an erasure to SC. -/

public section
namespace SSA.CASWinners.Proofs

open Nom RAV RAV.Atomic CASOutcomes
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {c d : St A (Atomic.asig A) X × Views A} {m n : Mem A} {B : Finset A} {i : Thr A}

theorem pool_view_le (step : RPoolStep (Atomic.mach A) c m B d n)
    (before : i ∈ c.1.threads) (after : i ∈ d.1.threads) :
    c.2.view i ≤ d.2.view i := by
  have grow (vs : Views A) (j : Thr A) (U : RA.View A) (hv : vs.view j ≤ U) :
      vs.view i ≤ (vs.setView j U).view i := by
    by_cases eq : i = j
    · subst j; rwa [Views.view_setView_self]
    · rw [Views.view_setView_of_ne _ eq]
  cases step with
  | @base σ vs j k arg κ _ _ _ b U _ act _ _ =>
    exact grow vs j U (viewGrows k arg _ m B b U n act)
  | @fork σ vs j κ _ a _ fresh _ _ =>
    have ne : i ≠ .inl a := by
      rintro rfl
      exact fresh (St.thr_dom_subset (supp_supports σ) (St.inl_mem_threads.1 before))
    exact (Views.view_setView_of_ne vs ne _).ge
  | @join σ vs j a κ _ _ _ =>
    have ne : i ≠ .inl a := by
      simp only [St.threads_dropThr, Finset.mem_erase] at after
      exact after.1
    exact (grow vs j _ (RA.View.le_sup_left _ _)).trans (Views.view_dropThr_of_ne _ ne).ge
  | detach => exact le_rfl
  | newlock | release => exact (Views.view_setLock ..).ge
  | acquire | destroy =>
    exact (grow _ _ _ (RA.View.le_sup_left _ _)).trans (Views.view_dropLock ..).ge

variable {Fam Fml : Type} [Nominal A Fam] [Nominal A Fml]
    {sem : RSem A (CMem A Fam) Fml} {app : Fam → Val A → Fml}
    {Q : Fam} {J : VAssn A Fam Fml} {l : A} {h : Hist A}

theorem tenure_unlock (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    (run : Tenure sem app Q J l i c m d n)
    (old : m.val l = some ⟨h⟩) (chain : h.Chain) (last : h.lastVal = .num 1)
    (seen : h.firstTs ≤ (c.2.view i).ts l) (past : Past h (.num 1) ((c.2.view i).ts l)) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n := by
  induction run generalizing h with
  | refl => exact (mustWrite_iff old chain).2 ⟨seen, last, past⟩
  | @step c c' d m m' n B step before after held _ ih =>
    have growth := pool_view_le step before after l
    by_cases eq : m.val l = m'.val l
    · exact ih (eq.symm.trans old) chain last (seen.trans growth) (past.mono growth)
    obtain ⟨q, owner⟩ := held eq
    obtain ⟨_, loc, hc, hv, hw, _⟩ := owner_history L mono ex owner
    exact ih loc hc hw hv ((pool_past step old chain loc hw past).mono growth)

theorem tenure_after_take (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ : Mem A} {V : RA.View A} (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : Step l (.num 0) (.num 1) V m₀ (.inr .unit) (c.2.view i) m)
    (run : Tenure sem app Q J l i c m d n) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n := by
  obtain ⟨_, _, pub, mem⟩ := (success_iff e hc).1 take
  let H := h.add (h.lastTs + 1) (Nat.succ_pos _) (.num 1, c.2.view i)
  have loc : m.val l = some ⟨H⟩ := by rw [mem, FMap.val_insert_self]
  have last : H.lastVal = .num 1 := Hist.lastVal_add _ _ _ (Nat.lt_succ_self _)
  have seen : H.lastTs ≤ (c.2.view i).ts l := by
    rw [show H.lastTs = h.lastTs + 1 from Hist.lastTs_add _ _ (Nat.lt_succ_self _),
      pub, casVw_ts_self]
    exact le_max_right _ _
  exact tenure_unlock L mono ex run loc (hc.add_succ _) last (H.firstTs_le_lastTs.trans seen)
    (last ▸ past_of_last seen)

theorem tenure_after_exchange (L : LockFam sem app Q J) (mono : sem.Mono) (ex : Exclusive J)
    {m₀ : Mem A} {V : RA.View A} (e : m₀.val l = some ⟨h⟩) (hc : h.Chain)
    (take : (Atomic.mach A).ActStep ⟨.inr .xchg, ((l, .num 1), V)⟩ m₀ B (.num 0, c.2.view i) m)
    (run : Tenure sem app Q J l i c m d n) :
    MustWrite l (.num 1) (.num 0) (d.2.view i) n := by
  obtain ⟨_, hs, mem, sub, _⟩ := take
  obtain ⟨read, view, store⟩ := xchg_mem_chain hc e hs mem sub
  exact tenure_after_take L mono ex e hc
    ((success_iff e hc).2 ⟨(xchg_mem e hs mem sub).1, read.symm, view, store⟩) run

end SSA.CASWinners.Proofs
