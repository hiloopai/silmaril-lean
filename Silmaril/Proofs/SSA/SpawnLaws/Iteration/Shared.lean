module

public import Silmaril.SSA.SpawnLaws.Iteration.Defs

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

universe u

open _root_.SSA Nom Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X X' Y Y' : Type u}

attribute [local instance] Machine.instNominalPUnit

open SepAlg

variable [Nominal 𝔸 X] {J : Set W} {D : Finset 𝔸} {h : W}
  {Q Q' : Finset 𝔸 → Set (X × W)}

-- Generalize Neel Krishnaswami's Safe.and₀ and Safe.roInv_joined.
theorem safe_and {c : Tree S.R X} (precise : Precise J) (s₁ : M.Safe J D c h Q)
    (s₂ : M.Safe J D c h Q') : M.Safe J D c h (fun d => Q d ∩ Q' d) := by
  refine ⟨fun d t k => M.Safe J d t k Q ∧ M.Safe J d t k Q', ⟨s₁, s₂⟩, ?_⟩
  rintro d t k ⟨u, v⟩
  obtain ⟨hs, hr, step⟩ := u.unfold
  obtain ⟨_, hr', step'⟩ := v.unfold
  refine ⟨hs, fun x e => ⟨hr x e, hr' x e⟩, fun a b f w ha hj hf => ?_⟩
  obtain ⟨no, next⟩ := step a b f w ha hj hf
  obtain ⟨_, next'⟩ := step' a b f w ha hj hf
  refine ⟨no, fun B N c' w' run apart => ?_⟩
  obtain ⟨k₁, a₁, b₁, h₁, j₁, f₁, u₁⟩ := next B N c' w' run apart
  obtain ⟨k₂, a₂, b₂, h₂, j₂, f₂, u₂⟩ := next' B N c' w' run apart
  cases join_cancel f₁ f₂
  cases precise h₁ h₂ j₁ j₂
  cases join_cancel j₁ j₂
  exact ⟨_, _, _, h₁, j₁, f₁, u₁, u₂⟩

theorem shared_roInv {c : Tree S.R (X × Th 𝔸 S)} (precise : Precise J) (joined : Sched.Joined c)
    (safe : M.Safe J D c h (spawnPost M J Q)) (keeps : M.Safe J D c h (keepPost h)) :
    M.Safe J D c h (spawnPost M J fun d => {p | p ∈ Q d ∧ p.2 = h}) := by
  obtain ⟨t, rfl⟩ := joined
  refine Safe.lift (((safe_and precise safe keeps).lift_inv).conseq ?_)
  rintro d ⟨x, k⟩ ⟨⟨k₁, k₂, j, hm, ht⟩, hk⟩
  obtain rfl : k₂ = emp := Safe.thread_ret ht
  obtain rfl : k₁ = k := join_func (join_emp k₁) j
  exact ⟨hm, hk⟩

-- A program safe with nothing shared preserves any shared part as a frame.
theorem safe_share {c : Tree S.R X} (safe : M.Safe {emp} D c h Q) : M.Safe J D c h Q := by
  refine ⟨fun d t k => M.Safe {emp} d t k Q, safe, ?_⟩
  intro d t k ht
  obtain ⟨hs, ret, step⟩ := ht.unfold
  refine ⟨hs, ret, fun a b f w ha hj hf => ?_⟩
  obtain ⟨af, jaf, jk⟩ := join_assoc hj hf
  obtain ⟨no, next⟩ := step emp k af w rfl (join_emp k) jk
  refine ⟨no, fun B N c' w' run apart => ?_⟩
  obtain ⟨k', _, _, rfl, j, jf, tail⟩ := next B N c' w' run apart
  cases join_func (join_emp k') j
  obtain ⟨b', j₁, j₂⟩ := join_assoc' jf jaf
  exact ⟨_, _, b', ha, j₁, j₂, tail⟩

end Silmaril.SSA.SpawnLaws.Proofs
