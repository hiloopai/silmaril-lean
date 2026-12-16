module

public import Silmaril.SSA.Refinement.IntermediateFault.Defs
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Setup
import Silmaril.Proofs.SSA.Refinement.IntermediateFault.Replay
import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolLawForkJoin.Thms
import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/-!
**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md` §4.11
at `1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
Silmaril's concrete instance of the third-thread obstruction to deriving
soundness of the intermediate pool from the validity of two replacements.
-/

public section
noncomputable section

namespace SSA.Refinement.IntermediateFault

open Nom SepAlg Pool
open scoped ProdAlg Pointwise

attribute [local instance] tokens parts

variable {w w' : World} {D B : Finset ℕ} {p : Resource} {c : Program} {k : Op}
  {Post : Finset ℕ → Set (PUnit × Resource)} {Sp : Finset ℕ → Set Resource}

namespace Proofs

variable {σ τ : Config} {t : ℕ} {N : Finset ℕ}

/-- Shapes of the two returning threads. The spend can only be reached
after a join that obtained the token. -/
private def Returning (c : Program) (p : Resource) : Prop :=
  c = done ∨ (c = receiver ∧ p = handle) ∨ (c = call .spend done ∧ p = owned)

/-- Track the actual deposits. The declared formula alone also admits the
empty part and cannot justify the receiver's continuation. -/
private structure Inv (σ : Config) : Prop where
  shape : ∀ t c p, σ.pool.val t = some (c, p) →
    Returning c p ∨ (t = 1 ∧ c = child ∧ p = owned ∧
      σ.th.val 1 = some (.unit, .running) ∧ σ.tok.val 1 = some .unit)
  stored : ∀ p, σ.th.val 1 = some (.unit, .stopped p) → p = owned

private theorem original_inv : Inv original := by
  refine ⟨?_, fun _ he => by rw [running] at he; cases he⟩
  intro t c p ht
  have hm := FMap.mem_dom_of_eq_some ht
  rw [live.1] at hm
  simp only [names, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl
  · cases Option.some.inj (entries.1.symm.trans ht)
    exact .inl (.inr (.inl ⟨rfl, rfl⟩))
  · cases Option.some.inj (entries.2.1.symm.trans ht)
    exact .inr ⟨rfl, rfl, rfl, running, token⟩
  · cases Option.some.inj (entries.2.2.symm.trans ht)
    exact .inl (.inl rfl)

private theorem Inv.update (h : Inv σ) (ok : Returning c p) : Inv (σ.setThr t c p) := by
  refine ⟨?_, h.stored⟩
  intro i d x he
  by_cases e : i = t
  · subst i
    simp only [Cfg.setThr, FMap.val_insert_self, Option.some.injEq] at he
    cases he
    exact .inl ok
  · exact h.shape i d x (by simpa [Cfg.setThr, e] using he)

private theorem Inv.step (h : Inv σ) (hs : Pool.Step machine sem σ emp t B N τ) : Inv τ := by
  obtain ⟨⟨c, p⟩, ht⟩ := FMap.mem_dom_iff.mp hs.mem_pool
  rcases h.shape t c p ht with (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, rfl, running, tok⟩
  · obtain ⟨_, _, rfl⟩ := hs.ret_inv ht
    refine ⟨?_, h.stored⟩
    intro i d x he
    by_cases e : i = t
    · simp [Cfg.putOut, Cfg.dropThr, e] at he
    · exact h.shape i d x (by simpa [Cfg.putOut, Cfg.dropThr, e] using he)
  · obtain ⟨pq, p', T', _, _, ha, rfl⟩ := hs.join_inv ht
    obtain ⟨⟨⟩, p₀, hj, he, hj', rfl⟩ := ha.join_inv
    obtain rfl := h.stored pq he
    have ep : p₀ = emp := join_cancel hj (join_comm (join_emp handle))
    subst p₀
    obtain rfl := join_func hj' (join_comm (join_emp owned))
    have h' : Inv (σ.withTbl (σ.toTbl.thDel 1)) := by
      refine ⟨?_, fun _ e => by simp [Cfg.withTbl, Tbl.thDel] at e⟩
      intro i d x hd
      rcases h.shape i d x hd with ok | ⟨_, _, _, hr, _⟩
      · exact .inl ok
      · cases he.symm.trans hr
    exact h'.update (.inr (.inr ⟨rfl, rfl⟩))
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := hs.base_inv ht
    exact h.update (.inl rfl)
  · obtain ⟨_, _, _, rfl⟩ := hs.stop_inv ht running tok
    refine ⟨?_, ?_⟩
    · intro i d x he
      by_cases e : i = 1
      · simp [Cfg.dropTok, Cfg.dropThr, e] at he
      rcases h.shape i d x (by simpa [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, e] using he)
        with ok | ⟨bad, _⟩
      · exact .inl ok
      · exact (e bad).elim
    · intro p he
      simpa [Cfg.dropTok, Cfg.dropThr, Cfg.withTbl, Tbl.thIns] using he.symm

private theorem receiver_ok (o : Option PUnit) : ¬ ThrFault machine sem D receiver handle o := by
  intro hf
  cases hf with
  | join e bad =>
    cases Tree.node_act_inj e
    exact bad ⟨.unit, emp, join_comm (join_emp handle)⟩
  | act e _ _ | frame e _ _ _ _ | fork e _ | stop e _ | detach e _ | newlock e _
    | acquire e _ | release e _ | destroy e _ => cases Tree.node_act_inj e

private theorem Inv.no_fault (h : Inv σ) : ¬ LFault machine sem D σ := by
  rintro ⟨t, c, p, ht, hf⟩
  have noStop : ∀ p' ∈ (∅ : Set Resource), ∃ Q, σ.tok.val t = some Q ∧ p' ∈ sem Q :=
    fun _ h => h.elim
  rcases h.shape t c p ht with (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl, rfl, _, tok⟩
  · exact (done_safe (Sp := fun _ => ∅)).not_thrFault noStop hf
  · exact receiver_ok _ hf
  · have safe : SafeRetRev machine sem D (call .spend done) owned :=
      spend_safe (fun π _ => Tree.smul_ret π PUnit.unit) (fun _ => done_safe)
    exact Machine.SafeDRev.not_thrFault safe noStop hf
  · exact (child_safe (Post := fun _ => ∅) (.inl rfl)).not_thrFault (fun _ hp => ⟨_, tok, hp⟩) hf

private theorem invariant :
    (sys machine sem idle).Always (fun u => Inv u.2.1) (names, original, .unit) := by
  refine Sys.always_of_inv (I := fun u => Inv u.2.1) ?_ (fun _ h => h) original_inv
  rintro u v h (hs | ⟨_, hm⟩)
  · cases hs with
    | mk _ step _ => exact h.step step
  · cases hm with
    | mk _ bad _ _ _ => exact bad.elim

theorem original_sound : Sound machine sem idle (names, original, .unit) :=
  Sound.of_known Machine.DetCounter.tok_w1 known fits (fun u hr => (invariant u hr).no_fault)

theorem original_deposit (hr : (sys machine sem idle).Reach (names, original, .unit) (D, σ, .unit))
    (he : σ.th.val 1 = some (.unit, .stopped p)) : p = owned :=
  (invariant _ hr).stored p he

/-- The new problem is on a run, not in the starting fit or the current heads. -/
theorem middle_ok : Ok machine sem idle (names, middle, .unit) := by
  have each (t : ℕ) (c : Program) (p : Resource) (ht : middle.pool.val t = some (c, p)) :
      ¬ ThrFault machine sem names c p (middle.tok.val t) ∧ Supports (↑names : Set ℕ) c := by
    by_cases e : t = 1
    · subst t
      simp only [middle, Cfg.setThr, FMap.val_insert_self, Option.some.injEq] at ht
      cases ht
      have h := replacement_safe (D := names) (Post := fun _ => ∅)
      exact ⟨h.not_thrFault (fun _ hp => ⟨_, token, hp⟩), h.supports⟩
    · exact original_sound.thread (by simpa [middle, Cfg.setThr, e] using ht)
  exact ⟨middle_fits, fun ⟨t, c, p, ht, hf⟩ => (each t c p ht).1 hf,
    fun t c p ht => (each t c p ht).2⟩

end Proofs

end SSA.Refinement.IntermediateFault
