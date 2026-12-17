module

import Silmaril.SSA.KrishnaswamiHereditaryDiv.Thms
import Silmaril.SSA.TotalRuns.Hereditary.Thms
import Silmaril.SSA.TotalClosureBounds.Thms

/-! Compare Neel Krishnaswami's two SC theorems at `0a48f25b` with
Silmaril's independent pool invariant and lockset tests.
See `NOTICES/KrishnaswamiSSA`. -/

namespace SSA.HereditaryDivClient

open Nom Pool SepAlg
open scoped Pointwise ProdAlg

universe u

/-- Choosing one ordinal per live thread converts the independent premise
to the author's invariant. No machine law or common ordinal is required. -/
theorem each_iff_stages {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
    [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
    [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}
    {D : Finset A} {σ : Cfg A S W F X} :
    TotalRuns.Hereditary.EachTotCl M sem lvl D σ ↔ ∃ rk, SC.Pool.StageCl M sem lvl D σ rk := by
  constructor
  · intro h
    have stages (i : A) : ∃ α, ∀ c p, σ.pool.val i = some (c, p) →
        SC.Pool.StageAt M sem lvl D (σ.tok.val i) c p α := by
      cases hit : σ.pool.val i with
      | none => exact ⟨0, by simp⟩
      | some pair =>
        obtain ⟨c, p⟩ := pair
        obtain ⟨V, Q, Sp, m, O, sub, ⟨α, stage⟩, stop⟩ := h i c p hit
        refine ⟨α, fun _ _ eq => ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact ⟨Q, Sp, V, m, O, sub, stage, stop⟩
    exact ⟨fun i => (stages i).choose, fun i => (stages i).choose_spec⟩
  · rintro ⟨rk, h⟩ i c p hit
    obtain ⟨Q, Sp, V, m, O, sub, stage, stop⟩ := h i c p hit
    exact ⟨V, Q, Sp, m, O, sub, ⟨rk i, stage⟩, stop⟩

open Designated Designated.Ref Designated.SC Designated.SC.Std

open Pool.TotalBounds.Example in
/-- All other hypotheses of the author's inference hold for the single
held lock. The negative instance forces the exit to inspect the lockset. -/
theorem lockExitReads : ¬ ∀ γ e, SSA.NoLockset (out.at γ e) := by
  intro free
  obtain ⟨st, below, eff, ro, _, bad⟩ := closure_counterexample
  exact bad (SSA.Ref.scTotCl_roInvAtR SSA.Std.equivariantD16 SSA.Std.noInventD16
    Heap.w1 SSA.Std.localActD16 free st (fun γ => SSA.Ref.scTotBelow_validAt_cl (below γ))
    eff ro Fx.one)

private noncomputable abbrev zeroCell (l : ℕ) := RunEffects.TotalInvariant.cell l 0

open RunEffects.TotalInvariant in
/-- At G1's strengthened post, threadwise totality fails. Starting from
the independent pointwise proof, the author's theorem excludes divergence
of the fork/join beside any fitting named observer. -/
theorem forkJoinTail (l : ℕ) {E : Pool.Env ℕ (Heap ℕ) T.Fml ((model ℕ).lab K)}
    [MulAction (FinPerm ℕ) E.Q] {D : Finset ℕ} {tbl : Tbl ℕ (Heap ℕ) T.Fml}
    {i : ℕ} {o : Option T.Fml} {q : E.Q} (env : supp ((.unit, l) : (model ℕ).env Γ) ⊆ D)
    (part : supp (zeroCell l) ⊆ D) (st : Start E D tbl i (zeroCell l) o q)
    (fit : Fits T.sem (Cfg.one tbl i (parallel.den (.unit, l)) (zeroCell l) o) (E.part q))
    (r : E.Q) :
    ¬ DivAt (model ℕ).Mt T.sem E D
      (Cfg.one tbl i (parallel.den (.unit, l)) (zeroCell l) o) q r := by
  have hc := SSA.Ref.scTotBelow_validAt_cl (strengthened_below (.unit, l))
  have ht := hc _ (admits l) D env part ⊤ ∅ (.inr rfl)
  apply SSA.SC.Pool.TotCl.not_divAt Heap.w1 (SSA.Ref.ModelD16.mt_persAct SSA.Std.localActD16 Heap.w1)
    SSA.Std.mt_equivariantD16 SSA.Std.mt_noInventD16 T.sem_smul ht subset_rfl st _ fit r
  refine StopOk.anti ?_ (stopOk_empty o)
  rintro _ _ ⟨_, e⟩
  exact e

end SSA.HereditaryDivClient
