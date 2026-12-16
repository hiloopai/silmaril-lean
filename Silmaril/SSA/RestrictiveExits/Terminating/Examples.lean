module

import Silmaril.SSA.RestrictiveExits.Terminating.Thms
import Silmaril.SSA.RestrictiveExits.Cycles.Thms

/-! Public clients for Neel Krishnaswami's λ_lab dead-entry rewrite. -/

open SSA SSA.Ref SSA.Std Silmaril.SSA.RestrictiveExits
open scoped ProdAlg
open Uniform.Stages

noncomputable section

private abbrev T := thr ℕ
private abbrev D := CDer (specs ℕ) (eff ℕ) (ax ℕ)
private abbrev K : LTyR T.parts [] ret := .arr .unit .emp .one

private theorem rewriteBlocks : LEqv (short (Γ := [])) padded :=
  .app_congr (.snd_congr (LEqv.fix_dead .stoup body (.snd (.snd .stoup))).symm) (.refl _)

-- The second block reaches the first, which jumps to the return label.
private theorem accepts : Terminating.Admitted (specs ℕ) .unit K short .emp := by
  intro γ _ w h
  exact (Terminating.heap_stages (B := .unit) (K := K) body γ (.inr ()) w).mpr ⟨2, h⟩

example (b : Bool) : D (.eqReg b K (short.emb T) (padded.emb T) .emp) :=
  Terminating.heap_lift rewriteBlocks accepts

example : ∃ ε, D (.reg .tot K (short.emb T) .emp ε) ∧ D (.reg .tot K (padded.emb T) .emp ε) := by
  obtain ⟨ε, d⟩ := Terminating.heap_reg_iff.mpr ⟨_, accepts⟩
  exact ⟨ε, d, Terminating.same_reg rewriteBlocks d⟩

-- This time the live entry itself never returns. Even the unpadded
-- scheduler has no total typing at any inhabited precondition.
example (P : CAssn T []) (h : (P.sat ()).Nonempty) (ε : Fx) :
    ¬ D (.reg .tot .top (Uniform.Scheduler.one.emb T) P ε) :=
  fun d => Cycles.padded_no_total h ε (Terminating.same_reg Uniform.Scheduler.dead_entry d)
