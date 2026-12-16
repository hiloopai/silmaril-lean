module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Out.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Out.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

namespace SSA

open Nom SepAlg

namespace Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}} {W : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X : Type} [Nominal 𝔸 X] {σ : St 𝔸 S X} {w : W}

theorem PoolFaults.proof_faultsIn (h : PoolFaults M σ w) : ∃ n, PoolFaultsIn M n σ w := by
  obtain ⟨σ', w', hr, hf⟩ := h
  induction hr with
  | refl => exact ⟨0, hf⟩
  | step hs _ ih =>
    obtain ⟨n, hn⟩ := ih hf
    exact ⟨n + 1, _, _, _, hs, hn⟩

theorem PoolFaultsIn.proof_smul (hE : M.Equivariant) (π : FinPerm 𝔸) :
    ∀ (n : ℕ) {σ : St 𝔸 S X} {w : W}, PoolFaultsIn M n σ w → PoolFaultsIn M n (π • σ) (π • w)
  | 0, _, _, h => PoolFault.smul hE h π
  | n + 1, _, _, ⟨_, _, _, hs, hn⟩ => ⟨_, _, _, hs.smul hE π, PoolFaultsIn.proof_smul hE π n hn⟩

theorem PoolFaultsIn.proof_avoid (hE : M.Equivariant) {n : ℕ} (h : PoolFaultsIn M (n + 1) σ w)
    (F : Finset 𝔸) :
    ∃ B σ' w', PoolStep M σ w B σ' w' ∧ Disjoint B F ∧ PoolFaultsIn M n σ' w' := by
  obtain ⟨B, σ', w', hs, hn⟩ := h
  obtain ⟨ρ, hρfix, hρD⟩ := exists_fresh_swap B (F ∪ supp σ ∪ supp w)
  have hfix' : ∀ b, b ∉ B → b ∈ F ∪ supp σ ∪ supp w → ρ b = b :=
    fun b h1 h2 => hρfix b h1 fun h3 => Finset.disjoint_left.1 hρD h3 h2
  have hρσ : ρ • σ = σ := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_st hB hb) (by simp [hb])
  have hρw : ρ • w = w := smul_eq_of_fixes_supp fun b hb =>
    hfix' b (fun hB => Finset.disjoint_left.1 hs.disjoint_w hB hb) (by simp [hb])
  have hs' := hs.smul hE ρ
  rw [hρσ, hρw] at hs'
  exact ⟨_, _, _, hs', hρD.mono_right fun b hb => by
    simp only [Finset.mem_union]; exact Or.inl (Or.inl hb), hn.proof_smul hE ρ n⟩

end Machine

namespace RAV

open Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{0}}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {Mem : Type} [NomSepAlg 𝔸 Mem]
  {X : Type} [Nominal 𝔸 X] {W : Type} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W} (R : Over M Mem)

theorem proof_rpoolFaults_of_faultsIn :
    ∀ (n : ℕ) (σ : St 𝔸 S X) (𝒱 : Views 𝔸) (m : Mem), PoolFaultsIn M n σ (R.erase m) →
      RPoolFaults R.MR (σ, 𝒱) m
  | 0, σ, 𝒱, m, h => ⟨_, _, .refl _ _, rpoolFault_of_poolFault R h 𝒱⟩
  | n + 1, σ, 𝒱, m, h => by
    by_cases hf : RPoolFault R.MR (σ, 𝒱) m
    · exact ⟨_, _, .refl _ _, hf⟩
    obtain ⟨B, σ', w', hs, hd, hn⟩ := h.proof_avoid R.sc_equivariant (supp 𝒱 ∪ supp m)
    obtain ⟨𝒱', m', hs', rfl⟩ := rpoolStep_of_poolStep R hs hf
      (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
    obtain ⟨c'', m'', hr, hf'⟩ := proof_rpoolFaults_of_faultsIn n σ' 𝒱' m' hn
    exact ⟨c'', m'', .step hs' hr, hf'⟩

theorem proof_rpoolFaults_of_poolFaults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (h : PoolFaults M c.1 (R.erase m)) : RPoolFaults R.MR c m := by
  obtain ⟨n, hn⟩ := h.proof_faultsIn
  exact proof_rpoolFaults_of_faultsIn R n c.1 c.2 m hn

theorem proof_rpoolExits_of_chain {MR : Machine 𝔸 (S.withView 𝔸) Mem}
    {a a₁ : (St 𝔸 S X × Views 𝔸) × Mem} {B : Finset 𝔸}
    (h : Chain (fun a B a' => RPoolStep MR a.1 a.2 B a'.1 a'.2) a B a₁) {x : X}
    (hx : a₁.1.1.Done x) : RPoolExits MR a.1 a.2 B x a₁.2 := by
  induction h with
  | refl a => exact .done hx
  | step hT _ ih => exact .step hT (ih hx)

theorem proof_rpoolExits_of_poolExits {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) {B : Finset 𝔸} {x : X} {w' : W}
    (h : PoolExits M c.1 (R.erase m) B x w') :
    ∃ B₁ x₁ m₁, RPoolExits R.MR c m B₁ x₁ m₁ ∧
      Res.mk B (x, w') = Res.mk B₁ (x₁, R.erase m₁) := by
  obtain ⟨B₁, x₁, w₁, σ₁, a₁, hch, ⟨hσ₁, hw₁, -⟩, hdone, heq⟩ :=
    PoolExits.chain R.sc_equivariant
      (R := fun σ w (a : (St 𝔸 S X × Views 𝔸) × Mem) =>
        a.1.1 = σ ∧ R.erase a.2 = w ∧ ¬ RPoolFaults R.MR a.1 a.2)
      (fun a => supp a.1.2 ∪ supp a.2)
      (fun a B a' => RPoolStep R.MR a.1 a.2 B a'.1 a'.2)
      (by
        rintro σ w ⟨⟨_, 𝒱⟩, m⟩ B σ' w' ⟨rfl, rfl, hnf⟩ hs hd
        obtain ⟨𝒱', m', hs', rfl⟩ := rpoolStep_of_poolStep R hs (not_fault_of_not_faults hnf)
          (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
        exact ⟨((σ', 𝒱'), m'), hs', rfl, rfl, not_faults_step hnf hs'⟩)
      h (a := (c, m)) ⟨rfl, rfl, hnf⟩
  subst hσ₁
  exact ⟨B₁, x₁, a₁.2, proof_rpoolExits_of_chain hch hdone, by rw [heq, hw₁]⟩

theorem RPoolDiverges.proof_erase {c : St 𝔸 S X × Views 𝔸} {m : Mem} (h : RPoolDiverges R.MR c m) :
    PoolDiverges M c.1 (R.erase m) := by
  refine ⟨fun σ w => ∃ 𝒱 m, R.erase m = w ∧ RPoolDiverges R.MR (σ, 𝒱) m, ⟨c.2, m, rfl, h⟩, ?_⟩
  rintro σ w ⟨𝒱, m, rfl, 𝓓, h0, hstep⟩
  rcases hstep _ _ h0 with hb | ⟨B, ⟨σ', 𝒱'⟩, m', hs, hd⟩
  · exact Or.inl hb
  · exact Or.inr ⟨B, σ', R.erase m', hs.erase R, 𝒱', m', rfl, 𝓓, hd, hstep⟩

theorem proof_rpoolDiverges_of_diverges {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) (h : M.withSched.Diverges (run c.1) (R.erase m)) :
    RPoolDiverges R.MR c m := by
  refine ⟨fun c m => M.withSched.Diverges (run c.1) (R.erase m) ∧ ¬ RPoolFaults R.MR c m,
    ⟨h, hnf⟩, ?_⟩
  rintro ⟨σ, 𝒱⟩ m ⟨hdiv, hnf⟩
  rcases diverges_run_step R.sc_equivariant hdiv (supp 𝒱 ∪ supp m) with hb | ⟨B, σ', w', hs, hd, hdiv'⟩
  · exact Or.inl hb
  · obtain ⟨𝒱', m', hs', rfl⟩ := rpoolStep_of_poolStep R hs (not_fault_of_not_faults hnf)
      (hd.mono_right Finset.subset_union_left) (hd.mono_right Finset.subset_union_right)
    exact Or.inr ⟨B, (σ', 𝒱'), m', hs', hdiv', not_faults_step hnf hs'⟩

@[local simp] theorem Over.proof_eraseRun_mk (B : Finset 𝔸) (x : X) (m : Mem) :
    R.eraseRun (Res.mk B (x, m)) = Res.mk B (x, R.erase m) :=
  rfl

open Classical in
theorem proof_outR_erase_of_not_faults {c : St 𝔸 S X × Views 𝔸} {m : Mem}
    (hnf : ¬ RPoolFaults R.MR c m) :
    (outR R.MR c m).map (fun O => Option.map R.eraseRun '' O) =
      M.withSched.out (run c.1) (R.erase m) := by
  have hsc : ¬ M.withSched.Faults (run c.1) (R.erase m) := fun hf =>
    hnf (proof_rpoolFaults_of_poolFaults R ((faults_run_iff R.sc_equivariant).1 hf))
  unfold outR Machine.out
  rw [RA.ifn hnf, RA.ifn hsc, Option.map_some]
  refine congrArg some (Set.ext fun o => ?_)
  constructor
  · rintro ⟨o', ho', rfl⟩
    rcases ho' with ⟨B, x, m', hex, rfl⟩ | ⟨hdiv, rfl⟩
    · exact Or.inl ⟨B, x, R.erase m', exits_of_poolExits (hex.erase R), rfl⟩
    · exact Or.inr ⟨(diverges_run_iff R.sc_equivariant).2 (hdiv.proof_erase R), rfl⟩
  · rintro (⟨B, x, w', hex, rfl⟩ | ⟨hdiv, rfl⟩)
    · obtain ⟨B₀, x₀, w₀, hp, heq⟩ := poolExits_of_exits R.sc_equivariant hex
      obtain ⟨B₁, x₁, m₁, hex', heq'⟩ := proof_rpoolExits_of_poolExits R hnf hp
      exact ⟨some (Res.mk B₁ (x₁, m₁)), Or.inl ⟨B₁, x₁, m₁, hex', rfl⟩, by
        rw [heq, heq']; rfl⟩
    · exact ⟨none, Or.inr ⟨proof_rpoolDiverges_of_diverges R hnf hdiv, rfl⟩, rfl⟩

open Classical in
theorem proof_outR_eq_none_iff {MR : Machine 𝔸 (S.withView 𝔸) Mem} {c : St 𝔸 S X × Views 𝔸} {m : Mem} :
    outR MR c m = none ↔ RPoolFaults MR c m := by
  unfold outR
  by_cases hf : RPoolFaults MR c m
  · rw [RA.ifp hf]; exact ⟨fun _ => hf, fun _ => rfl⟩
  · rw [RA.ifn hf]; exact ⟨fun h => (Option.some_ne_none _ h).elim, fun h => (hf h).elim⟩

end RAV

end SSA
