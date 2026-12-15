module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms
import Silmaril.Proofs.SSA.Krishnaswami.Run.Basic

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Runs of leaves

The runs of `ret x` and of `⊥`, and their `out`.  These check the definitions of
`SSA/Run/Defs.lean` on the two trees that have no step.
-/

@[expose] public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

variable {M} in
theorem StepN.step {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸} (h : M.StepN c w B N c' w') :
    M.Step c w B c' w' := by
  obtain ⟨a, κ, O, b, hc, hstep, hmem, hsub, hav, hdis, hc', -⟩ := h
  exact ⟨a, κ, O, b, hc, hstep, hmem, hsub, hav, hdis, hc'⟩

variable {M} in
theorem Step.stepN {c c' : Tree S.R X} {w w' : W} {B : Finset 𝔸} (h : M.Step c w B c' w') :
    ∃ N, M.StepN c w B N c' w' := by
  obtain ⟨a, κ, O, b, hc, hstep, hmem, hsub, hav, hdis, hc'⟩ := h
  exact ⟨_, a, κ, O, b, hc, hstep, hmem, hsub, hav, hdis, hc', rfl⟩

variable {M} in
/-- The names a step makes private are among those it shows. -/
theorem StepN.subset {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (h : M.StepN c w B N c' w') : B ⊆ N := by
  obtain ⟨a, κ, O, b, -, -, -, hsub, -, -, -, rfl⟩ := h
  exact hsub

variable {M} in
/-- The names of the state after a step are among those it shows. -/
theorem StepN.supp_state {c c' : Tree S.R X} {w w' : W} {B N : Finset 𝔸}
    (h : M.StepN c w B N c' w') : supp w' ⊆ N := by
  obtain ⟨a, κ, O, b, -, -, -, -, -, -, -, rfl⟩ := h
  rw [supp_prod]
  exact Finset.subset_union_right

theorem not_step_ret {x : X} {w : W} {B : Finset 𝔸} {c' : Tree S.R X} {w' : W} :
    ¬ M.Step (Tree.ret x) w B c' w' :=
  proof_not_step_ret M

theorem not_step_bot {w : W} {B : Finset 𝔸} {c' : Tree S.R X} {w' : W} :
    ¬ M.Step (⊥ : Tree S.R X) w B c' w' :=
  proof_not_step_bot M

theorem exits_ret_iff {x y : X} {w w' : W} {B : Finset 𝔸} :
    M.Exits (Tree.ret x : Tree S.R X) w B y w' ↔ B = ∅ ∧ y = x ∧ w' = w :=
  proof_exits_ret_iff M

theorem not_exits_bot {w w' : W} {B : Finset 𝔸} {y : X} :
    ¬ M.Exits (⊥ : Tree S.R X) w B y w' :=
  proof_not_exits_bot M

/-- A tree with no step reaches only itself. -/
theorem reaches_eq_of_no_step {c c' : Tree S.R X} {w w' : W}
    (hn : ∀ B c' w', ¬ M.Step c w B c' w') (h : M.Reaches c w c' w') : c' = c ∧ w' = w :=
  proof_reaches_eq_of_no_step M hn h

theorem not_faults_ret {x : X} {w : W} : ¬ M.Faults (Tree.ret x : Tree S.R X) w :=
  proof_not_faults_ret M

theorem not_faults_bot {w : W} : ¬ M.Faults (⊥ : Tree S.R X) w :=
  proof_not_faults_bot M

theorem diverges_bot {w : W} : M.Diverges (⊥ : Tree S.R X) w :=
  proof_diverges_bot M

theorem not_diverges_ret {x : X} {w : W} : ¬ M.Diverges (Tree.ret x : Tree S.R X) w :=
  proof_not_diverges_ret M

/-- `out(ret x, w) = { ν∅. (x, w) }`. -/
theorem out_ret (x : X) (w : W) :
    M.out (Tree.ret x : Tree S.R X) w = some {some (Res.mk ∅ (x, w))} :=
  proof_out_ret M x w

/-- `out(⊥, w) = { ⊥ }`. -/
theorem out_bot (w : W) : M.out (⊥ : Tree S.R X) w = some {none} :=
  proof_out_bot M w

end Machine

end SSA
