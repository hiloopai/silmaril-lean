module

public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.DetCounterDiv

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetCounterDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

section Bot

variable {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

/-- A run of `⊥` is moves of the environment.  They are a run of any tree with the same part, and
the frame of the state that they come to fits the part. -/
theorem ARuns.bot_any {E : Env 𝔸 W} {D : Finset 𝔸} {c₁ : Tree S.R Z} {h h₁ : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D (⊥ : Tree S.R Z) h q B N c₁ h₁ q') (c : Tree S.R Z) :
    E.Fits h q → M.ARuns E D c h q B N c h q' ∧ h₁ = h ∧ E.Fits h q' :=
  ARuns.proof_bot_any r c

end Bot

namespace DetCounter

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem smul_freeBot (π : FinPerm 𝔸) : π • freeBot.{u} = freeBot :=
  proof_smul_freeBot π

theorem freeBot_step : (mach 𝔸).Step freeBot Tok.held ∅ ⊥ Tok.absent :=
  proof_freeBot_step

theorem step_freeBot {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeBot w B c₁ w₁) : w = Tok.held ∧ c₁ = ⊥ ∧ w₁ = Tok.absent :=
  proof_step_freeBot hs

/-- `free; ⊥` has one outcome from the token: it diverges. -/
theorem oneOut_freeBot : (mach 𝔸).OneOut freeBot Tok.held :=
  proof_oneOut_freeBot

/-- `free; ⊥` has `Ψ_det` at the token: one outcome in every frame. -/
theorem psiDet_freeBot (D : Finset 𝔸) : (mach 𝔸).psiDet PUnit D freeBot Tok.held :=
  proof_psiDet_freeBot D

/-- The configurations of `free; ⊥` beside an environment: the tree with the token, at a state
whose frame fits the token; or `⊥`. -/
theorem runs_freeBot_inv {E : Env 𝔸 Tok.{u}} {D B N : Finset 𝔸}
    {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}} {q q₁ : E.Q}
    (r : (mach 𝔸).ARuns E D c h q B N c₁ h₁ q₁) :
    (c = freeBot ∧ h = Tok.held ∧ E.Fits Tok.held q) ∨ c = ⊥ →
      (c₁ = freeBot ∧ h₁ = Tok.held ∧ E.Fits Tok.held q₁) ∨ c₁ = ⊥ :=
  proof_runs_freeBot_inv r

/-- `free; ⊥` diverges beside an environment at a state whose frame fits the token. -/
theorem aDiv_freeBot {E : Env 𝔸 Tok.{u}} (D : Finset 𝔸) {q : E.Q} (hf : E.Fits Tok.held q) :
    (mach 𝔸).ADiv E D freeBot Tok.held q :=
  proof_aDiv_freeBot D hf

/-- `free; ⊥` has `Ψ_nb` at the token: at each state that it comes to, it diverges. -/
theorem psiNb_freeBot (D : Finset 𝔸) : (mach 𝔸).psiNb PUnit D freeBot Tok.held :=
  proof_psiNb_freeBot D

/-- `⊥` refines `free; ⊥` along frames: `free; ⊥` waits as `⊥` does, and then diverges. -/
theorem refNom_bot_freeBot (s : Finset 𝔸) :
    (mach 𝔸).RefNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held :=
  proof_refNom_bot_freeBot s

/-- The run of `free; ⊥` beside `env` in which the environment takes the token. -/
theorem runs_freeBot (D : Finset 𝔸) :
    (mach 𝔸).ARuns (env 𝔸) D freeBot Tok.held Tok.absent (∅ ∪ ∅) (∅ ∪ ∅) ⊥ Tok.absent Tok.held :=
  proof_runs_freeBot D

/-- `⊥` does not agree with `free; ⊥` along frames: beside the environment that takes the token,
`free; ⊥` gives the token up and the environment takes it; `⊥` holds the token, so the
environment cannot move.  `free; ⊥` covers a state that `⊥` does not. -/
theorem not_agreeNom_bot_freeBot (s : Finset 𝔸) :
    ¬ (mach 𝔸).AgreeNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held :=
  proof_not_agreeNom_bot_freeBot s

/-- **The statement (4) with `Ψ_nb` of the right side added is false.**  In a machine that has
all that the theorems on `≈_∥` ask (equivariant, no invented name, (W1), every action keeps the
frame), and with the names of the trees and of the part known: `⊥` refines `free; ⊥` along
frames, `⊥` has `Ψ_nb`, `free; ⊥` has `Ψ_det` and `Ψ_nb`, and the two do not agree along
frames. -/
theorem det_nb_false (s D : Finset 𝔸) :
    (mach 𝔸).Equivariant ∧ (mach 𝔸).NoInvent ∧ NomSepAlg.W1 𝔸 Tok.{u} ∧
      (∀ a, (mach 𝔸).PersAct a) ∧
      Supports (↑s : Set 𝔸) freeBot.{u} ∧ supp (𝔸 := 𝔸) Tok.held.{u} ⊆ s ∧
      (mach 𝔸).RefNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held ∧
      (mach 𝔸).psiNb PUnit D (⊥ : Tree sig.{u}.R PUnit.{u + 1}) Tok.held ∧
      (mach 𝔸).psiDet PUnit D freeBot Tok.held ∧
      (mach 𝔸).psiNb PUnit D freeBot Tok.held ∧
      ¬ (mach 𝔸).AgreeNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held :=
  proof_det_nb_false s D

end DetCounter

end Machine

end SSA
