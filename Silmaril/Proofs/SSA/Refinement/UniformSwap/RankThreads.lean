module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankActions
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.RankPast

/-!
# From the fourteen thread laws to marked satisfaction

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6
and refinement §4.14. Uses the run calculus of
`aec6fb553e800aebde68380dab7b86ef6da49fba`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC

open _root_.SSA.Designated.Ref
open Nom Pool Pool.UniformSwap SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  {S : Sig} {B : S.BaseDes} {N : S.ThrDes} {I : Model A B W}
  (T : ThrModel I.toInterpretation N)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 A W)
  (hl : ∀ a, I.mach.LocalAct a)


open Pool.UniformSwap.Proofs

theorem MarkProofs.detachFork {X Z : Type} [Nominal A X] (v : A) (F G : T.Fml)
    (c : T.Tr Z) (r : A → T.Tr X) {D : Finset A} {p : Part A W T.Fml}
    (l : SafeRetRev I.Mt T.sem D (detachT T v (forkT T F G c r)) p)
    (h : SafeRetRev I.Mt T.sem D (forkT T F G c fun b => detachT T v (r b)) p) :
    MarkEq I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D
      (detachT T v (forkT T F G c r)) (forkT T F G c fun b => detachT T v (r b)) p :=
  ⟨l, h, demands_detach_fork l h, demands_fork_detach l h⟩

set_option maxHeartbeats 400000 in
include he hi hw hl in
theorem MarkProofs.threads
    (branch : ∀ (X : Type) [Nominal A X], LocalDivergence.FiniteBranching I.Mt T.sem X)
    {Es : EffSem I} {𝓔 : CEffAlg T} {Ax : CAx T}
    (inner : (EqSem.marks T he hi hw hl).SatRun Es 𝓔 Ax false) :
    (EqSem.marks T he hi hw hl).SatRun Es 𝓔 Ax true := by
  intro Γ ξ l L r₁ r₂ P₀ law hv hv' γ q mem D hD hp
  have l := hv γ q mem D hD hp
  have r := hv' γ q mem D hD hp
  have a := safeD_univ l
  have b := safeD_univ r
  have H := Model.mt_equivariant he
  have J := Model.mt_noInvent hi hw
  have P := Model.mt_persAct hl hw
  suffices h : MarkEq I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r₁.den γ) (r₂.den γ) q.1 from
    ⟨l.names he hw hD hp, r.names he hw hD hp, h.forward, h.backward⟩
  have base (c : RunOrder.Ref.CLaw 𝓔 Ax (fun j => j.Valid Es) false L r₁ r₂ P₀) :
      MarkEq I.Mt T.sem (fun _ => Set.univ) (fun _ => ∅) D (r₁.den γ) (r₂.den γ) q.1 := by
    have e := inner c hv hv' γ q mem D hD hp
    exact ⟨a, b, e.forward, e.backward⟩
  cases law with
  | ax h => exact base (.ax h)
  | observe _ _ h1 h2 => exact base (.observe _ _ h1 h2)
  | observeDiscard _ _ => exact base (.observeDiscard _ _)
  | discard _ h1 h2 => exact base (.discard _ h1 h2)
  | duplicate _ h1 h2 => exact base (.duplicate _ h1 h2)
  | commuteRo _ h1 h2 h3 h4 => exact base (.commuteRo _ h1 h2 h3 h4)
  | forkJoin F G c t =>
    rw [den_forkJoin, forkT_join] at a ⊢
    rw [den_seq_wk] at b ⊢
    have child := CTm.den_childStops c γ
    refine ⟨a, b, ?_, ?_⟩
    · intro U sub k E act T' i o x st _ fit yes
      exact rank_fork_join k child (b.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        E T' i o x st fit yes
    · intro U sub k E act T' i o x st _ fit yes
      exact rank_join_fork hw H T.sem_smul k child
        (a.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl))
        (b.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)) E T' i o x st fit yes
  | forkFork =>
    rw [den_forkFork] at a ⊢
    rw [den_forkFork_swap] at b ⊢
    exact ⟨a, b, demands_fork_fork hw H T.sem_smul a b, demands_fork_fork hw H T.sem_smul b a⟩
  | forkFirst F G d _ hc pure ent total =>
    rw [den_forkFirst] at a ⊢
    rw [den_firstFork] at b ⊢
    exact rank_fork_first (branch _) hw H J P T.sem_smul (CTm.den_childStops d γ)
      (CTm.den_local_reg hl hw _ hc γ) (forkFirst_tot hw F G pure ent total mem hD hp) a b
  | forkPast F G c _ hd total =>
    rw [den_forkPast] at a ⊢
    rw [den_pastFork] at b ⊢
    exact rank_fork_past (branch _) hw H J P T.sem_smul (CTm.den_local_reg hl hw _ hd γ)
      (forkPast_tot hw F total mem hD hp (a.unfold.fork (F.at γ) (G.at γ) _ rfl).1) a b
  | joinJoin =>
    simp only [CTm.den_join] at a b ⊢
    exact ⟨a, b, demands_join_join a b, demands_join_join b a⟩
  | detachFork v F G c r₀ =>
    rw [den_detachFork] at a ⊢
    rw [den_forkDetach] at b ⊢
    exact MarkProofs.detachFork T (T.tidN.nm (I.val v.lg γ)) (F.at γ) (G.at γ) (c.den γ)
      (fun x => r₀.den (γ, T.tidN.of x)) a b
  | newlockDestroy =>
    rw [den_newlockDestroy] at a ⊢
    exact demands_newlock_destroy hw H T.sem_smul a b
  | acquireRelease F v =>
    rw [CTm.den_acquire, CTm.den_release] at a ⊢
    obtain ⟨_, full⟩ := lock_full F v mem
    exact demands_acquire_release hw H T.sem_smul full a b
  | detachJoin =>
    simp only [CTm.den_detach, CTm.den_join] at a b ⊢
    exact ⟨a, b, demands_detach_past (k := .join) (by simp) (by simp) a b,
      demands_past_detach (k := .join) (by simp) (by simp) a b⟩
  | detachDetach =>
    simp only [CTm.den_detach] at a b ⊢
    exact ⟨a, b, demands_detach_past (k := .detach) (by simp) (by simp) a b,
      demands_past_detach (k := .detach) (by simp) (by simp) a b⟩
  | detachNewlock =>
    rw [den_detachNewlock] at a ⊢
    rw [den_newlockDetach] at b ⊢
    exact ⟨a, b, demands_detach_past (k := .newlock) (by simp) (by simp) a b,
      demands_past_detach (k := .newlock) (by simp) (by simp) a b⟩
  | detachAcquire =>
    simp only [CTm.den_detach, CTm.den_acquire] at a b ⊢
    exact ⟨a, b, demands_detach_past (k := .acquire) (by simp) (by simp) a b,
      demands_past_detach (k := .acquire) (by simp) (by simp) a b⟩
  | detachRelease =>
    simp only [CTm.den_detach, CTm.den_release] at a b ⊢
    exact ⟨a, b, demands_detach_past (k := .release) (by simp) (by simp) a b,
      demands_past_detach (k := .release) (by simp) (by simp) a b⟩
  | detachDestroy =>
    simp only [CTm.den_detach, CTm.den_destroy] at a b ⊢
    exact ⟨a, b, demands_detach_past (k := .destroy) (by simp) (by simp) a b,
      demands_past_detach (k := .destroy) (by simp) (by simp) a b⟩

end SSA.Designated.SC
