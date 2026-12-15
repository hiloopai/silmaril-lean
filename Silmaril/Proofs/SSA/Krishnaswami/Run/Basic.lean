module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/Basic.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W) {X : Type u} [Nominal 𝔸 X]

theorem proof_not_step_ret {x : X} {w : W} {B : Finset 𝔸} {c' : Tree S.R X} {w' : W} :
    ¬ M.Step (Tree.ret x) w B c' w' := by
  rintro ⟨a, κ, _, _, h, _⟩
  exact Tree.ret_ne_node x a κ h

theorem proof_not_step_bot {w : W} {B : Finset 𝔸} {c' : Tree S.R X} {w' : W} :
    ¬ M.Step (⊥ : Tree S.R X) w B c' w' := by
  rintro ⟨a, κ, _, _, h, _⟩
  exact Tree.bot_ne_node a κ h

theorem proof_exits_ret_iff {x y : X} {w w' : W} {B : Finset 𝔸} :
    M.Exits (Tree.ret x : Tree S.R X) w B y w' ↔ B = ∅ ∧ y = x ∧ w' = w := by
  constructor
  · intro h
    generalize hc : (Tree.ret x : Tree S.R X) = c at h
    cases h with
    | ret x' w => exact ⟨rfl, (Tree.ret_inj hc).symm, rfl⟩
    | step hs _ => subst hc; exact (M.proof_not_step_ret hs).elim
  · rintro ⟨rfl, rfl, rfl⟩
    exact Exits.ret _ _

theorem proof_not_exits_bot {w w' : W} {B : Finset 𝔸} {y : X} :
    ¬ M.Exits (⊥ : Tree S.R X) w B y w' := by
  intro h
  generalize hc : (⊥ : Tree S.R X) = c at h
  cases h with
  | ret => exact Tree.bot_ne_ret _ hc
  | step hs _ => subst hc; exact M.proof_not_step_bot hs

theorem proof_reaches_eq_of_no_step {c c' : Tree S.R X} {w w' : W}
    (hn : ∀ B c' w', ¬ M.Step c w B c' w') (h : M.Reaches c w c' w') : c' = c ∧ w' = w := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step hs _ => exact (hn _ _ _ hs).elim

theorem proof_not_faults_ret {x : X} {w : W} : ¬ M.Faults (Tree.ret x : Tree S.R X) w := by
  rintro ⟨c', w', a, κ, hr, hc, _⟩
  obtain ⟨rfl, rfl⟩ := M.proof_reaches_eq_of_no_step (fun _ _ _ => M.proof_not_step_ret) hr
  exact Tree.ret_ne_node x a κ hc

theorem proof_not_faults_bot {w : W} : ¬ M.Faults (⊥ : Tree S.R X) w := by
  rintro ⟨c', w', a, κ, hr, hc, _⟩
  obtain ⟨rfl, rfl⟩ := M.proof_reaches_eq_of_no_step (fun _ _ _ => M.proof_not_step_bot) hr
  exact Tree.bot_ne_node a κ hc

theorem proof_diverges_bot {w : W} : M.Diverges (⊥ : Tree S.R X) w :=
  ⟨fun c _ => c = ⊥, rfl, fun _ _ h => Or.inl h⟩

theorem proof_not_diverges_ret {x : X} {w : W} : ¬ M.Diverges (Tree.ret x : Tree S.R X) w := by
  rintro ⟨D, hD, hstep⟩
  rcases hstep _ _ hD with h | ⟨B, c', w', hs, _⟩
  · exact Tree.bot_ne_ret x h.symm
  · exact M.proof_not_step_ret hs

theorem proof_out_ret (x : X) (w : W) :
    M.out (Tree.ret x : Tree S.R X) w = some {some (Res.mk ∅ (x, w))} := by
  rw [out, ite_eq_right M.proof_not_faults_ret]
  congr 1
  ext o
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, M.proof_exits_ret_iff, M.proof_not_diverges_ret,
    false_and, or_false]
  constructor
  · rintro ⟨B, y, w', ⟨rfl, rfl, rfl⟩, rfl⟩; rfl
  · rintro rfl; exact ⟨∅, x, w, ⟨rfl, rfl, rfl⟩, rfl⟩

theorem proof_out_bot (w : W) : M.out (⊥ : Tree S.R X) w = some {none} := by
  rw [out, ite_eq_right M.proof_not_faults_bot]
  congr 1
  ext o
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, M.proof_not_exits_bot, false_and, exists_false,
    false_or, M.proof_diverges_bot, true_and]

end Machine

end SSA
