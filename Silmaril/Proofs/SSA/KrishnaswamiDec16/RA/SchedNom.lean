module

public import Silmaril.SSA.KrishnaswamiDec16.RA.SchedNom.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/SchedNom.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

namespace RAV

namespace Views

variable (π : FinPerm 𝔸) (𝒱 : Views 𝔸)

theorem proof_smul_view (i : Thr 𝔸) : π • 𝒱.view i = (π • 𝒱).view (π • i) := by
  cases i with
  | inl a =>
    show π • ((𝒱.thr.val a).getD RA.View.zero) = (((π • 𝒱.thr).val (π a)).getD RA.View.zero)
    rw [FMap.smul_val, FinPerm.inv_apply_self]
    cases 𝒱.thr.val a <;> rfl
  | inr u => rfl

theorem proof_smul_lock (ℓ : 𝔸) : π • 𝒱.lock ℓ = (π • 𝒱).lock (π ℓ) := by
  show π • ((𝒱.lk.val ℓ).getD RA.View.zero) = (((π • 𝒱.lk).val (π ℓ)).getD RA.View.zero)
  rw [FMap.smul_val, FinPerm.inv_apply_self]
  cases 𝒱.lk.val ℓ <;> rfl

theorem proof_smul_setView (i : Thr 𝔸) (V : RA.View 𝔸) :
    π • 𝒱.setView i V = (π • 𝒱).setView (π • i) (π • V) := by
  cases i with
  | inl a =>
    show mk (π • 𝒱.main) (π • 𝒱.thr.insert a V) (π • 𝒱.lk) =
      mk (π • 𝒱.main) ((π • 𝒱.thr).insert (π a) (π • V)) (π • 𝒱.lk)
    rw [FMap.smul_insert]
  | inr u => rfl

theorem proof_smul_dropThr (a : 𝔸) : π • 𝒱.dropThr a = (π • 𝒱).dropThr (π a) := by
  show mk (π • 𝒱.main) (π • 𝒱.thr.erase a) (π • 𝒱.lk) =
    mk (π • 𝒱.main) ((π • 𝒱.thr).erase (π a)) (π • 𝒱.lk)
  rw [FMap.smul_erase]

theorem proof_smul_setLock (ℓ : 𝔸) (V : RA.View 𝔸) :
    π • 𝒱.setLock ℓ V = (π • 𝒱).setLock (π ℓ) (π • V) := by
  show mk (π • 𝒱.main) (π • 𝒱.thr) (π • 𝒱.lk.insert ℓ V) =
    mk (π • 𝒱.main) (π • 𝒱.thr) ((π • 𝒱.lk).insert (π ℓ) (π • V))
  rw [FMap.smul_insert]

theorem proof_smul_dropLock (ℓ : 𝔸) : π • 𝒱.dropLock ℓ = (π • 𝒱).dropLock (π ℓ) := by
  show mk (π • 𝒱.main) (π • 𝒱.thr) (π • 𝒱.lk.erase ℓ) =
    mk (π • 𝒱.main) (π • 𝒱.thr) ((π • 𝒱.lk).erase (π ℓ))
  rw [FMap.smul_erase]

end Views

variable {S : ActSig.{0}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {Mem : Type} [NomSepAlg 𝔸 Mem] {MR : Machine 𝔸 (S.withView 𝔸) Mem} {X : Type} [Nominal 𝔸 X]

theorem RPoolStep.proof_smul (hE : MR.Equivariant) {c c' : St 𝔸 S X × Views 𝔸} {m m' : Mem}
    {B : Finset 𝔸} (h : RPoolStep MR c m B c' m') (π : FinPerm 𝔸) :
    RPoolStep MR (π • c) (π • m) (B.map π.toEmbedding) (π • c') (π • m') := by
  cases h with
  | @base σ 𝒱 i k v κ _ _ _ b V' htr hact hB hB' =>
    have hact' : MR.ActStep (⟨k, ((π • v : S.Arg k), (π • 𝒱).view (π • i))⟩ : (S.withView 𝔸).Act)
        (π • m) (B.map π.toEmbedding) ((π • b : S.Ret k), π • V') (π • m') := by
      rw [← Views.proof_smul_view]
      exact Machine.ActStep.smul hE π hact
    have h1 := RPoolStep.base (St.tree_smul_node htr π) hact' (disjoint_map_supp_smul hB π)
      (disjoint_map_supp_smul hB' π)
    have e : π • κ (π⁻¹ • (π • b : S.Ret k)) = π • κ b := by rw [inv_smul_smul]
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _ (π • σ.setTree i (κ b), π • 𝒱.setView i V') _
    rw [St.smul_setTree, Views.proof_smul_setView, ← e]
    exact h1
  | @fork σ 𝒱 i κ _ a htr ha ha𝒱 ham =>
    have h1 := RPoolStep.fork (MR := MR) (St.tree_smul_node htr π) (not_mem_supp_smul ha π)
      (not_mem_supp_smul ha𝒱 π) (not_mem_supp_smul ham π)
    have e : π • κ (π⁻¹ • (Sum.inl (π a) : (thrSig 𝔸 S).Ret (.inr .fork))) =
        π • κ (Sum.inl a) :=
      congrArg (fun r => π • κ r) (by
        show (Sum.inl (π⁻¹ (π a)) : 𝔸 ⊕ PUnit) = Sum.inl a
        rw [FinPerm.inv_apply_self])
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ (Sum.inl a))).addThr a (κ (Sum.inr PUnit.unit)),
        π • 𝒱.setView (Sum.inl a) (𝒱.view i)) _
    rw [St.smul_addThr, St.smul_setTree, Views.proof_smul_setView, Views.proof_smul_view, ← e,
      Finset.map_singleton]
    exact h1
  | @join σ 𝒱 i a κ _ htr hjr =>
    have h1 := RPoolStep.join (MR := MR) (𝒱 := π • 𝒱) (m := π • m) (St.tree_smul_node htr π)
      (St.joinReady_smul.2 hjr)
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ PUnit.unit)).dropThr a,
        π • (𝒱.setView i (𝒱.view i ⊔ 𝒱.view (Sum.inl a))).dropThr a) _
    rw [St.smul_dropThr, St.smul_setTree, Views.proof_smul_dropThr, Views.proof_smul_setView,
      RA.View.smul_sup, Views.proof_smul_view, Views.proof_smul_view, Finset.map_empty]
    exact h1
  | @detach σ 𝒱 i a κ _ htr hj =>
    have h1 := RPoolStep.detach (MR := MR) (𝒱 := π • 𝒱) (m := π • m) (St.tree_smul_node htr π)
      (St.joinable_smul.2 hj)
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ PUnit.unit)).detach a, π • 𝒱) _
    rw [St.smul_detach, St.smul_setTree, Finset.map_empty]
    exact h1
  | @newlock σ 𝒱 i κ _ ℓ htr hl hl𝒱 hlm =>
    have h1 := RPoolStep.newlock (MR := MR) (St.tree_smul_node htr π) (not_mem_supp_smul hl π)
      (not_mem_supp_smul hl𝒱 π) (not_mem_supp_smul hlm π)
    have e : π • κ (π⁻¹ • (π ℓ : (thrSig 𝔸 S).Ret (.inr .newlock))) = π • κ ℓ :=
      congrArg (fun r => π • κ r) (by
        show π⁻¹ (π ℓ) = ℓ
        rw [FinPerm.inv_apply_self])
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ ℓ)).setLock ℓ LockSt.free, π • 𝒱.setLock ℓ (𝒱.view i)) _
    rw [St.smul_setLock, St.smul_setTree, Views.proof_smul_setLock, Views.proof_smul_view, ← e,
      Finset.map_singleton]
    exact h1
  | @acquire σ 𝒱 i ℓ κ _ htr hl =>
    have h1 := RPoolStep.acquire (MR := MR) (𝒱 := π • 𝒱) (m := π • m)
      (St.tree_smul_node htr π) ((St.smul_lk_val π σ ℓ).trans hl)
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.held,
        π • (𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) _
    rw [St.smul_setLock, St.smul_setTree, Views.proof_smul_dropLock, Views.proof_smul_setView,
      RA.View.smul_sup, Views.proof_smul_view, Views.proof_smul_lock, Finset.map_empty]
    exact h1
  | @release σ 𝒱 i ℓ κ _ htr hl =>
    have h1 := RPoolStep.release (MR := MR) (𝒱 := π • 𝒱) (m := π • m)
      (St.tree_smul_node htr π) ((St.smul_lk_val π σ ℓ).trans hl)
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ PUnit.unit)).setLock ℓ LockSt.free, π • 𝒱.setLock ℓ (𝒱.view i)) _
    rw [St.smul_setLock, St.smul_setTree, Views.proof_smul_setLock, Views.proof_smul_view,
      Finset.map_empty]
    exact h1
  | @destroy σ 𝒱 i ℓ κ _ htr hl =>
    have h1 := RPoolStep.destroy (MR := MR) (𝒱 := π • 𝒱) (m := π • m)
      (St.tree_smul_node htr π) ((St.smul_lk_val π σ ℓ).trans hl)
    show RPoolStep MR (π • σ, π • 𝒱) (π • m) _
      (π • (σ.setTree i (κ PUnit.unit)).dropLock ℓ,
        π • (𝒱.setView i (𝒱.view i ⊔ 𝒱.lock ℓ)).dropLock ℓ) _
    rw [St.smul_dropLock, St.smul_setTree, Views.proof_smul_dropLock, Views.proof_smul_setView,
      RA.View.smul_sup, Views.proof_smul_view, Views.proof_smul_lock, Finset.map_empty]
    exact h1

theorem RPoolFault.proof_smul (hE : MR.Equivariant) {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolFault MR c m) (π : FinPerm 𝔸) : RPoolFault MR (π • c) (π • m) := by
  cases h with
  | @base σ 𝒱 i k v κ _ htr hf =>
    refine RPoolFault.base (𝒱 := π • 𝒱) (St.tree_smul_node htr π) ?_
    rw [← Views.proof_smul_view]
    have h1 := hE π (⟨k, (v, 𝒱.view i)⟩ : (S.withView 𝔸).Act) m
    rw [hf] at h1
    exact h1
  | @join σ 𝒱 i a κ _ htr hnj =>
    exact RPoolFault.join (𝒱 := π • 𝒱) (St.tree_smul_node htr π)
      fun h => hnj (St.joinable_smul.1 h)
  | @detach σ 𝒱 i a κ _ htr hnj =>
    exact RPoolFault.detach (𝒱 := π • 𝒱) (St.tree_smul_node htr π)
      fun h => hnj (St.joinable_smul.1 h)
  | @acquire σ 𝒱 i ℓ κ _ htr hl =>
    exact RPoolFault.acquire (𝒱 := π • 𝒱) (St.tree_smul_node htr π)
      ((St.smul_lk_val π σ ℓ).trans hl)
  | @release σ 𝒱 i ℓ κ _ htr hl =>
    exact RPoolFault.release (𝒱 := π • 𝒱) (St.tree_smul_node htr π)
      fun h => hl ((St.smul_lk_val π σ ℓ).symm.trans h)
  | @destroy σ 𝒱 i ℓ κ _ htr hl =>
    exact RPoolFault.destroy (𝒱 := π • 𝒱) (St.tree_smul_node htr π)
      fun h => hl ((St.smul_lk_val π σ ℓ).symm.trans h)

theorem RPoolFaults.proof_faultsIn {c : St 𝔸 S X × Views 𝔸} {m : Mem} (h : RPoolFaults MR c m) :
    ∃ n, RPoolFaultsIn MR n c m := by
  obtain ⟨c', m', hr, hf⟩ := h
  induction hr with
  | refl => exact ⟨0, hf⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih hf
    exact ⟨n + 1, _, _, _, hs, hn⟩

theorem RPoolFaultsIn.proof_smul (hE : MR.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {c : St 𝔸 S X × Views 𝔸} {m : Mem}, RPoolFaultsIn MR n c m →
      RPoolFaultsIn MR n (π • c) (π • m)
  | 0, _, _, h => RPoolFault.proof_smul hE h π
  | n + 1, _, _, ⟨_, _, _, hs, hn⟩ => ⟨_, _, _, hs.proof_smul hE π, RPoolFaultsIn.proof_smul hE π n hn⟩

theorem RPoolFaultsIn.proof_avoid (hE : MR.Equivariant) {n : ℕ} {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : RPoolFaultsIn MR (n + 1) c m) (F : Finset 𝔸) :
    ∃ B c' m', RPoolStep MR c m B c' m' ∧ Disjoint B F ∧ RPoolFaultsIn MR n c' m' := by
  obtain ⟨B, c', m', hs, hn⟩ := h
  obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F ∪ supp c.1 ∪ supp c.2 ∪ supp m)
  have hfix' : ∀ b, b ∉ B → b ∈ F ∪ supp c.1 ∪ supp c.2 ∪ supp m → ρ b = b :=
    fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
  have hρσ : ρ • c.1 = c.1 := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
  have hρ𝒱 : ρ • c.2 = c.2 := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_views hB hb) (by simp [hb])
  have hρc : ρ • c = c := Prod.ext hρσ hρ𝒱
  have hρm : ρ • m = m := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_mem hB hb) (by simp [hb])
  have hs' := hs.proof_smul hE ρ
  rw [hρc, hρm] at hs'
  exact ⟨_, _, _, hs', hρD.mono_right fun b hb => by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl (Or.inl hb)), hn.proof_smul hE ρ n⟩

end RAV

end SSA
