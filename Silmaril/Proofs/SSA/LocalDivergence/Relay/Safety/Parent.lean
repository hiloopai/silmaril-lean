module

public import Silmaril.SSA.LocalDivergence.Relay.Machine.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Program.Thms
public import Silmaril.SSA.LocalDivergence.Relay.Sem.Thms
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Nodes
import Silmaril.Proofs.SSA.LocalDivergence.Relay.Safety.Worker

/-!
# Safety of one relay round

The parent transfers the whole credential and half its channel share at
the fork. On acceptance it returns the payload unchanged, keeping the other
half of the original share and the handle for the next round.

See NOTICES/KrishnaswamiSSA for attribution to Neel Krishnaswami and source revision.
-/

namespace SSA.LocalDivergence.Relay.Proofs.Safety
open Nom SepAlg
open scoped ProdAlg

variable {X : Type} [Nominal ℤ X]
  {Q : Finset ℤ → Set (X × PartR)} {Sp : Finset ℤ → Set PartR} {D : Finset ℤ}
  {f : Tag → ℤ → Code X} {a : Tag} {x : ℤ} {prev : Option ℤ} {p : PartR}

private theorem safe_take
    (hf : ∀ (E : Finset ℤ) b y p', Supports (↑E : Set ℤ) (f b y) →
      Sub (handling wire b.1 false) p' → engine.SafeD sem Q Sp E (f b y) p')
    (hs : Supports (↑D : Set ℤ) (parent f (.take a x))) (hp : Sub (handling wire (a.1 + 1) false) p) :
    engine.SafeD sem Q Sp D (parent f (.take a x)) p := by
  rw [parent_take] at hs ⊢
  obtain ⟨t, hj⟩ := hp
  refine Machine.SafeD.fold (stepAcquire (cl := fraction (a.1 + 1) false .channel) hs rfl hj ?_)
  rintro _ ⟨m, rfl⟩ s p' h₁ h₂ hs'
  rw [parent_look] at hs' ⊢
  refine Machine.SafeD.fold (stepRead hs' (payload_sub (Sub.of_join_right h₂)) ?_)
  intro E he
  by_cases h : accepts a m
  · simp only [h, ↓reduceIte, parent_give, parent_finish] at he ⊢
    obtain ⟨_, hrj, hj'⟩ := join_assoc' (join_comm h₂) h₁
    exact Machine.SafeD.fold (stepRelease (i := a.1 + 1) he hj' ⟨m, rfl⟩ hrj
      fun _ hj'' he' => hf E _ _ _ he' (Sub.of_join_right hj''))
  · simp only [h] at he ⊢
    exact Machine.SafeD.fold (stepBlocked he)

public theorem safe_parent
    (hf : ∀ (E : Finset ℤ) b y p', Supports (↑E : Set ℤ) (f b y) →
      Sub (handling wire b.1 false) p' → engine.SafeD sem Q Sp E (f b y) p')
    (hs : Supports (↑D : Set ℤ) (parent f (.pick a prev))) (hp : Sub (handling wire a.1 false) p) :
    engine.SafeD sem Q Sp D (parent f (.pick a prev)) p := by
  rw [parent_pick] at hs ⊢
  apply Machine.safeD_base hs
  intro g w hj
  refine ⟨pick_safe, fun B b w' hb _ => ?_⟩
  obtain ⟨_, _, hw'⟩ := actStep_pick.mp hb
  subst w'
  refine ⟨p.1, hj, ?_⟩
  have hs' := supportsAfter hs b w w
  rw [parent_mint] at hs' ⊢
  refine Machine.SafeD.fold (stepLock hs' (r := emp) rfl (join_comm (join_emp p)) ?_)
  intro ℓ p' hj' he
  rw [parent_fork] at he ⊢
  have hseal : Join p (sealPart ℓ (select prev b.2) 0) p' := by
    simpa only [sealPart, fraction_zero] using hj'
  obtain ⟨_, hpart⟩ := hp
  obtain ⟨pp, hpp, hhalf⟩ := join_assoc' hpart (join_handling wire a.1)
  obtain ⟨pc, hpc, hsplit⟩ := join_assoc hhalf hseal
  refine Machine.safeD_fork he (precise _) hpc (join_comm hsplit) fun z _ => ?_
  have hc := Tree.supports_sub_of_supports he (Finset.subset_insert z _) (r := .inr PUnit.unit)
    (fun _ _ => rfl)
  have ht := Tree.supports_sub_of_supports he (Finset.subset_insert z _) (r := .inl z)
    (fun _ hz => congrArg Sum.inl (hz z (Finset.mem_insert_self z _)))
  exact ⟨safe_work hc (Owned.of_send hpc), fun _ hhandle =>
    safe_take hf ht ((Sub.of_join_right hpp).trans (Sub.of_join_left hhandle))⟩

end SSA.LocalDivergence.Relay.Proofs.Safety
