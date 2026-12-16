module

public import Silmaril.SSA.DeadlockOutcomes.Defs
public import Silmaril.SSA.ClosedPoolSafety.Thms

/-! New proofs about the scheduler and closed pools of Neel Krishnaswami's *SSA v2*. -/

public section

universe u

namespace SSA.DeadlockOutcomes.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {R : Type u} {O O' O'' : Set (Outcome R)}

theorem below_refl (O : Set (Outcome R)) : Below O O :=
  ⟨fun _ h _ => h, id⟩

/-- Both readings of refinement induce the same equality. -/
theorem below_both_iff : Below O O' ∧ Below O' O ↔ O = O' := by
  constructor
  · rintro ⟨h, k⟩
    ext a
    by_cases ha : a = .deadlock
    · subst a
      exact ⟨k.2, h.2⟩
    · exact ⟨fun hx => h.1 a hx ha, fun hx => k.1 a hx ha⟩
  · rintro rfl
    exact ⟨below_refl _, below_refl _⟩

/-- On fault-free programs the missing observation is exactly possible deadlock. -/
theorem eq_iff_legacy (hf : .fault ∉ O) (hf' : .fault ∉ O') :
    O = O' ↔ legacy O = legacy O' ∧ (.deadlock ∈ O ↔ .deadlock ∈ O') := by
  constructor
  · rintro rfl
    exact ⟨rfl, Iff.rfl⟩
  · rintro ⟨he, hd⟩
    simp only [legacy, hf, hf', ↓reduceIte, Option.some.injEq] at he
    ext a
    cases a with
    | fault => exact iff_of_false hf hf'
    | deadlock => exact hd
    | diverge => exact Set.ext_iff.mp he none
    | exit r => exact Set.ext_iff.mp he (some r)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {σ : St 𝔸 S X} {w : W} {c : Tree S.R X}
  {P : Set W} {Q : Set (X × W)}

/-- Forgetting blocked runs and masking faults recovers the pinned semantics, even on faults. -/
theorem legacy_outcomes : legacy (outcomes M c w) = M.out c w := by
  classical
  unfold legacy Machine.out
  change (if M.Faults c w then none else some _) = _
  split
  · rfl
  · congr 1
    ext x
    cases x with
    | none =>
      change M.Diverges c w ↔ _
      simp
    | some r =>
      change M.ExitsTo c w r ↔ _
      simp [Machine.ExitsTo]

/-- Adequacy at all four tags, with exits compared up to renaming. -/
theorem outcomes_run (hE : M.Equivariant) :
    outcomes M.withSched (run σ) w = pool M σ w := by
  ext a
  cases a with
  | exit r => exact Machine.exitsTo_run_iff hE
  | fault => exact Machine.faults_run_iff hE
  | deadlock => exact Machine.blocked_run_iff hE
  | diverge => exact Machine.diverges_run_iff hE

theorem legacy_pool (hE : M.Equivariant) : legacy (pool M σ w) = M.withSched.out (run σ) w := by
  rw [← outcomes_run hE, legacy_outcomes]

/-- Progress ensures that even a pool with no legacy outcome has an observation. -/
theorem pool_nonempty (hE : M.Equivariant) (hI : M.NoInvent) :
    (pool M σ w).Nonempty := by
  by_cases hf : M.PoolFaults σ w
  · exact ⟨.fault, hf⟩
  by_cases hb : M.PoolDeadlocks σ w
  · exact ⟨.deadlock, hb⟩
  by_cases hd : M.PoolDiverges σ w
  · exact ⟨.diverge, hd⟩
  obtain ⟨B, x, v, h⟩ := ClosedPoolSafety.pool_exit hE hI
    (mt (Machine.faults_run_iff hE).mp hf) (mt (Machine.blocked_run_iff hE).mp hb)
    (mt (Machine.diverges_run_iff hE).mp hd)
  exact ⟨.exit _, B, x, v, h, rfl⟩

theorem legacy_empty_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.out (run σ) w = some ∅ ↔ pool M σ w = {.deadlock} := by
  rw [← legacy_pool hE]
  constructor
  · intro h
    have hf : .fault ∉ pool M σ w := by
      intro hf
      simp [legacy, hf] at h
    simp only [legacy, hf, ↓reduceIte, Option.some.injEq] at h
    have he : ∀ r, embed r ∉ pool M σ w := fun r hr =>
      Set.notMem_empty r (h ▸ (show r ∈ embed ⁻¹' pool M σ w from hr))
    have hs : pool M σ w ⊆ {.deadlock} := by
      intro a ha
      cases a with
      | exit r => exact (he (some r) ha).elim
      | fault => exact (hf ha).elim
      | diverge => exact (he none ha).elim
      | deadlock => rfl
    obtain ⟨a, ha⟩ := pool_nonempty (σ := σ) (w := w) hE hI
    have hd := Set.mem_singleton_iff.mp (hs ha)
    exact Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (hd ▸ ha))
  · intro h
    rw [h]
    simp [legacy, Set.ext_iff, embed, Option.forall]

/-- Partial correctness allows both infinite and blocked runs. -/
theorem triple_iff :
    M.Triple c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      outcomes M c w ⊆ insert .deadlock (insert .diverge (framed Q g)) := by
  constructor
  · intro ht h hp g w hj a ha
    obtain ⟨hf, he⟩ := ht h hp g w hj
    cases a with
    | fault => exact (hf ha).elim
    | deadlock => exact Or.inl rfl
    | diverge => exact Or.inr (Or.inl rfl)
    | exit r =>
      obtain ⟨B, x, v, he', rfl⟩ := ha
      obtain ⟨C, y, k, u, hr, rest⟩ := he B x v he'
      exact Or.inr (Or.inr ⟨C, y, k, u, congrArg Outcome.exit hr, rest⟩)
  · intro ht h hp g w hj
    specialize ht h hp g w hj
    constructor
    · intro hf
      have := ht (show .fault ∈ outcomes M c w from hf)
      simp [framed] at this
    · intro B x v he
      have := ht (show .exit (Res.mk B (x, v)) ∈ outcomes M c w from ⟨B, x, v, he, rfl⟩)
      simpa [framed] using this

/-- Adding nonblocking to partial correctness still admits divergence. -/
theorem partial_nb_iff :
    (M.Triple c P Q ∧ ∀ h ∈ P, ∀ g w, Join h g w → ¬ M.Blocked c w) ↔
      ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ insert .diverge (framed Q g) := by
  rw [triple_iff]
  constructor
  · rintro ⟨ht, hb⟩ h hp g w hj a ha
    rcases ht h hp g w hj ha with rfl | ok
    · exact (hb h hp g w hj ha).elim
    · exact ok
  · intro ht
    refine ⟨fun h hp g w hj _ ha => Or.inr (ht h hp g w hj ha), ?_⟩
    intro h hp g w hj hb
    have := ht h hp g w hj (show .deadlock ∈ outcomes M c w from hb)
    simp [framed] at this

/-- Total correctness requires a framed exit at every observation. -/
theorem tripleTotal_iff :
    M.TripleTotal c P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w → outcomes M c w ⊆ framed Q g := by
  constructor
  · rintro ⟨ht, hn⟩ h hp g w hj a ha
    rcases triple_iff.mp ht h hp g w hj ha with rfl | rfl | ok
    · exact ((hn h hp g w hj).2 ha).elim
    · exact ((hn h hp g w hj).1 ha).elim
    · exact ok
  · intro ht
    refine ⟨triple_iff.mpr (fun h hp g w hj _ ha => Or.inr (Or.inr (ht h hp g w hj ha))), ?_⟩
    intro h hp g w hj
    specialize ht h hp g w hj
    constructor
    · intro hd
      have := ht (show .diverge ∈ outcomes M c w from hd)
      simp [framed] at this
    · intro hb
      have := ht (show .deadlock ∈ outcomes M c w from hb)
      simp [framed] at this

/-- The operational total triple has a nonvacuous characterization on the pool. -/
theorem pool_total_iff (hE : M.Equivariant) (hI : M.NoInvent) :
    M.withSched.TripleTotal (run σ) P Q ↔ ∀ h ∈ P, ∀ g w, Join h g w →
      (pool M σ w).Nonempty ∧ pool M σ w ⊆ framed Q g := by
  rw [tripleTotal_iff]
  simp only [outcomes_run hE, pool_nonempty hE hI, true_and]

end SSA.DeadlockOutcomes.Proofs

namespace SSA.DeadlockOutcomes.Proofs

open Nom SepAlg Ref ClosedPoolSafety
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} [Nonempty T.Fml] {Sg : Specs I} {𝓔 : CEffAlg T}
  {Ax : CAx T} {A : S.Ty} {Q : CAssn T [A]} {φ : Fx} {P : CAssn T []}
  {r : CTm T [] (.arr A) .reg} {ε : 𝓔.E []} {h g w : W}

/-- A derived total SSA region has a possible exit and only framed exits,
on the full ghost machine, without any fairness or nonblocking effect premise. -/
theorem typed_total (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W) (hl : ∀ a, I.mach.LocalAct a)
    (hsg : ∀ f, (Sg.sp f).Valid (Sg.fresh f)) {R : CRule → Prop}
    (hr : ¬ R .eqEffectReg) (hlab : ¬ R .eqEffectLab)
    (hd : CDerOn Sg 𝓔 Ax R (.reg .tot (.arr A ((Ref.obsA T [A] ⊤ ∅).star Q) φ) r P ε))
    (hp : (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 W T.Fml) ∈ P.sat (PUnit.unit : I.env []))
    (hj : Join h g w) :
    (pool I.M (closedPool r) w).Nonempty ∧
      pool I.M (closedPool r) w ⊆ framed (Machine.plus (exitPostT Q)) g := by
  have ht := CDerOn.run_tripleTotal_model he hi h1 h2 hl hsg hr hlab hd (Pre := {h})
    (fun _ hx => (Set.mem_singleton_iff.mp hx).symm ▸ hp)
  exact (pool_total_iff (Machine.withGhost_equivariant he) (Machine.withGhost_noInvent hi h1)).mp
    ht h rfl g w hj

end SSA.DeadlockOutcomes.Proofs
