module

public import Silmaril.SSA.Krishnaswami.Thread.DetCounterDiv.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/DetCounterDiv.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]

section Bot

variable {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {Z : Type u} [Nominal 𝔸 Z]

theorem ARuns.proof_bot_any {E : Env 𝔸 W} {D : Finset 𝔸} {c₁ : Tree S.R Z} {h h₁ : W} {q q' : E.Q}
    {B N : Finset 𝔸} (r : M.ARuns E D (⊥ : Tree S.R Z) h q B N c₁ h₁ q') (c : Tree S.R Z) :
    E.Fits h q → M.ARuns E D c h q B N c h q' ∧ h₁ = h ∧ E.Fits h q' := by
  generalize ht : (⊥ : Tree S.R Z) = t at r
  induction r with
  | refl D c₀ h q => exact fun hf => ⟨ARuns.refl D c h q, rfl, hf⟩
  | step _ hs _ _ _ _ =>
    subst ht
    exact (M.not_step_bot hs).elim
  | move hm hj hd hdh _ ih =>
    intro _
    obtain ⟨r', e, hf'⟩ := ih ht ⟨_, hj⟩
    exact ⟨ARuns.move hm hj hd hdh r', e, hf'⟩

end Bot

namespace DetCounter

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_freeBot (π : FinPerm 𝔸) : π • freeBot.{u} = freeBot := by
  rw [freeBot, Tree.smul_node]
  exact congrArg (Tree.node aFree) (funext fun _ => Tree.smul_bot π)

theorem proof_freeBot_step : (mach 𝔸).Step freeBot Tok.held ∅ ⊥ Tok.absent :=
  ⟨aFree, fun _ => ⊥, _, PUnit.unit, rfl, rfl, rfl, Finset.empty_subset _,
    ⟨∅, fun π _ => proof_smul_freeBot π, Finset.disjoint_empty_left _⟩,
    Finset.disjoint_empty_left _, rfl⟩

theorem proof_step_freeBot {w w₁ : Tok.{u}} {B : Finset 𝔸} {c₁ : Tree sig.{u}.R PUnit.{u + 1}}
    (hs : (mach 𝔸).Step freeBot w B c₁ w₁) : w = Tok.held ∧ c₁ = ⊥ ∧ w₁ = Tok.absent := by
  obtain ⟨O, b, hst, hmem, rfl⟩ := step_node (a := aFree) (κ := fun _ => ⊥) hs
  obtain ⟨rfl, ho⟩ := step_free hst hmem
  exact ⟨rfl, rfl, mk_snd ho⟩

theorem proof_oneOut_freeBot : (mach 𝔸).OneOut freeBot Tok.held := by
  refine ⟨?_, Or.inl ⟨Diverges.step proof_freeBot_step (mach 𝔸).diverges_bot, ?_⟩⟩
  · rintro ⟨c₁, w₁, a, κ, hr, rfl, hst⟩
    rcases reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
    · obtain rfl := Tree.node_act_inj (h1 : Tree.node a κ = Tree.node aFree fun _ => ⊥)
      cases hst
    · obtain ⟨-, rfl, rfl⟩ := proof_step_freeBot hs
      rcases reaches_cases hr with ⟨h1, rfl⟩ | ⟨B, c', w', hs, hr⟩
      · exact Tree.bot_ne_node _ _ h1.symm
      · exact ((mach 𝔸).not_step_bot hs).elim
  · rintro o ⟨B, x, w', he, rfl⟩
    rcases exits_cases he with ⟨h1, -⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact absurd h1.symm (Tree.ret_ne_node _ _ _)
    obtain ⟨-, rfl, rfl⟩ := proof_step_freeBot hs
    rcases exits_cases he with ⟨h1, -⟩ | ⟨B₁, B₂, c₁, w₁, hs, he⟩
    · exact Tree.bot_ne_ret _ h1
    · exact absurd hs (mach 𝔸).not_step_bot

theorem proof_psiDet_freeBot (D : Finset 𝔸) : (mach 𝔸).psiDet PUnit D freeBot Tok.held := by
  refine psiDet_iff.2 fun g w hj => ?_
  obtain ⟨-, rfl⟩ := join_held hj
  exact proof_oneOut_freeBot

theorem proof_runs_freeBot_inv {E : Env 𝔸 Tok.{u}} {D B N : Finset 𝔸}
    {c c₁ : Tree sig.{u}.R PUnit.{u + 1}} {h h₁ : Tok.{u}} {q q₁ : E.Q}
    (r : (mach 𝔸).ARuns E D c h q B N c₁ h₁ q₁) :
    (c = freeBot ∧ h = Tok.held ∧ E.Fits Tok.held q) ∨ c = ⊥ →
      (c₁ = freeBot ∧ h₁ = Tok.held ∧ E.Fits Tok.held q₁) ∨ c₁ = ⊥ := by
  induction r with
  | refl D c h q => exact id
  | step hj hs hj' _ _ ih =>
    rintro (⟨rfl, -, -⟩ | rfl)
    · exact ih (Or.inr (proof_step_freeBot hs).2.1)
    · exact ((mach 𝔸).not_step_bot hs).elim
  | move hm hj _ _ _ ih =>
    rintro (⟨rfl, rfl, -⟩ | rfl)
    · exact ih (Or.inl ⟨rfl, rfl, _, hj⟩)
    · exact ih (Or.inr rfl)

theorem proof_aDiv_freeBot {E : Env 𝔸 Tok.{u}} (D : Finset 𝔸) {q : E.Q} (hf : E.Fits Tok.held q) :
    (mach 𝔸).ADiv E D freeBot Tok.held q := by
  obtain ⟨w, hw⟩ := hf
  obtain ⟨hg, rfl⟩ := join_held hw
  exact ADiv.step (Or.inr ⟨hg, rfl⟩) proof_freeBot_step (Or.inr ⟨hg, rfl⟩)
    (Finset.disjoint_empty_left _) (ADiv.bot _ _ _)

theorem proof_psiNb_freeBot (D : Finset 𝔸) : (mach 𝔸).psiNb PUnit D freeBot Tok.held := by
  intro g w hj
  obtain ⟨-, rfl⟩ := join_held hj
  refine ⟨proof_oneOut_freeBot.1, fun E _ D₁ q q' _ _ _ hf B N c₁ h' r => ?_⟩
  rcases proof_runs_freeBot_inv r (Or.inl ⟨rfl, rfl, hf⟩) with ⟨rfl, rfl, hf'⟩ | rfl
  · exact Or.inr ⟨B, N, freeBot, Tok.held, r, proof_aDiv_freeBot (E := E.still) _ hf'⟩
  · exact Or.inr ⟨B, N, ⊥, h', r, ADiv.bot _ _ _⟩

theorem proof_refNom_bot_freeBot (s : Finset 𝔸) :
    (mach 𝔸).RefNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held := by
  constructor
  · rintro E _ D q - - - hf N q'' o ⟨B, x, h', e, rfl⟩
    exact (AExits.not_bot e).elim
  · rintro E _ D q - - - hf q' hc
    obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 hc
    exact (r.proof_bot_any freeBot hf).1.covers
  · rintro E _ D q - - - hf q' hd
    obtain ⟨B, N, c₁, h₁, r, -⟩ := aDivAt_iff.1 hd
    obtain ⟨r', -, hf'⟩ := r.proof_bot_any freeBot hf
    exact aDivAt_iff.2 ⟨B, N, freeBot, Tok.held, r', proof_aDiv_freeBot _ hf'⟩
  · rintro E _ D q - - - hf hi
    refine AInfs.coind (fun D c h q => c = freeBot ∧ h = Tok.held ∧ E.Fits Tok.held q ∧
      (mach 𝔸).AInfs E D (⊥ : Tree sig.{u}.R PUnit.{u + 1}) Tok.held q) ⟨rfl, rfl, hf, hi⟩ ?_
    rintro D c h q ⟨rfl, rfl, hf, hi⟩
    obtain ⟨B, N, c₁, h₁, q₁, N₀, q₂, w, r, hmv, hj, hd, hdh, hi'⟩ := hi.unfold
    obtain ⟨r', rfl, -⟩ := r.proof_bot_any freeBot hf
    obtain rfl := r.of_bot
    exact ⟨B, N, freeBot, Tok.held, q₁, N₀, q₂, w, r', hmv, hj, hd, hdh, rfl, rfl, ⟨w, hj⟩, hi'⟩

theorem proof_runs_freeBot (D : Finset 𝔸) :
    (mach 𝔸).ARuns (env 𝔸) D freeBot Tok.held Tok.absent (∅ ∪ ∅) (∅ ∪ ∅) ⊥ Tok.absent Tok.held :=
  ARuns.step (E := env 𝔸) (q := Tok.absent) (Or.inr ⟨rfl, rfl⟩) proof_freeBot_step
    (Or.inr ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _)
    (ARuns.move (E := env 𝔸) (q := Tok.absent) (q' := Tok.held) (N := ∅) (acc := true)
      ⟨rfl, rfl, rfl⟩ (Or.inl ⟨rfl, rfl⟩) (Finset.disjoint_empty_left _)
      (Finset.disjoint_empty_left _) (ARuns.refl _ _ _ _))

theorem proof_not_agreeNom_bot_freeBot (s : Finset 𝔸) :
    ¬ (mach 𝔸).AgreeNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held := by
  intro hag
  have hf : (env 𝔸).Fits Tok.held Tok.absent := ⟨Tok.held, Or.inr ⟨rfl, rfl⟩⟩
  have h2 := (hag.covers (env 𝔸) s Tok.absent subset_rfl (env_named s) (fun _ _ => rfl)
    hf Tok.held).2 (proof_runs_freeBot s).covers
  obtain ⟨B, N, c₁, h₁, r⟩ := aCovers_iff.1 h2
  obtain ⟨-, -, w, hw⟩ := r.proof_bot_any ⊥ hf
  have hg : Tok.held = Tok.absent := (join_held hw).1
  cases hg

theorem proof_det_nb_false (s D : Finset 𝔸) :
    (mach 𝔸).Equivariant ∧ (mach 𝔸).NoInvent ∧ NomSepAlg.W1 𝔸 Tok.{u} ∧
      (∀ a, (mach 𝔸).PersAct a) ∧
      Supports (↑s : Set 𝔸) freeBot.{u} ∧ supp (𝔸 := 𝔸) Tok.held.{u} ⊆ s ∧
      (mach 𝔸).RefNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held ∧
      (mach 𝔸).psiNb PUnit D (⊥ : Tree sig.{u}.R PUnit.{u + 1}) Tok.held ∧
      (mach 𝔸).psiDet PUnit D freeBot Tok.held ∧
      (mach 𝔸).psiNb PUnit D freeBot Tok.held ∧
      ¬ (mach 𝔸).AgreeNom s (⊥ : Tree sig.{u}.R PUnit.{u + 1}) freeBot Tok.held :=
  ⟨mach_equivariant, mach_noInvent, tok_w1, mach_persAct, fun π _ => proof_smul_freeBot π,
    (supp_tok _).subset.trans (Finset.empty_subset _), proof_refNom_bot_freeBot s,
    fun _ w _ => ⟨(mach 𝔸).not_faults_bot, NbAt.bot D w⟩, proof_psiDet_freeBot D, proof_psiNb_freeBot D,
    proof_not_agreeNom_bot_freeBot s⟩

end DetCounter

end Machine

end SSA
