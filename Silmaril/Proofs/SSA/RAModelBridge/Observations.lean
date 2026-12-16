module

public import Silmaril.Proofs.SSA.RAModelBridge.Soundness

public section

/-! Reflection of reachable faults and comparison of scheduler observations. -/
namespace SSA.RAModelBridge.Proofs
open Nom SepAlg
open scoped Pointwise ProdAlg
noncomputable section
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {root : A} {c d : Config A X} {s u : Scheduler A X} {w w' : Heap A}

-- The fresh-swap argument follows Krishnaswami's Machine.PoolExits.chain.
-- Keep a permutation on the tail when the endpoint need not be an exit.
private theorem lift_reaches (hr : (Std.model A).Mt.PoolReaches s w u w') (π : FinPerm A)
    (hw : c.mem.WF) (he : π • s = c.pool) (he' : π • w = c.mem.heap) :
    ∃ B d, Run root c B d ∧ ∃ ρ : FinPerm A, ρ • u = d.pool ∧ ρ • w' = d.mem.heap := by
  induction hr generalizing c π with
  | refl => exact ⟨_, _, .refl _, π, he, he'⟩
  | @step s s' _ w w₁ _ B hs _ ih =>
    have h := hs.smul Std.mt_equivariant π
    rw [he, he'] at h
    let F := c.known ∪ supp c.mem.clock
    obtain ⟨ρ, hfix, hf⟩ := exists_fresh_swap (B.map π.toEmbedding) (F ∪ supp c.pool ∪ supp c.mem.heap)
    have fix : ∀ b, b ∉ B.map π.toEmbedding → b ∈ F ∪ supp c.pool ∪ supp c.mem.heap → ρ b = b :=
      fun b h1 h2 => hfix b h1 fun h3 => Finset.disjoint_left.mp hf h3 h2
    have e : ρ • c.pool = c.pool := smul_eq_of_fixes_supp fun b hb =>
      fix b (fun hB => Finset.disjoint_left.mp h.disjoint_st hB hb) (by simp [hb])
    have e' : ρ • c.mem.heap = c.mem.heap := smul_eq_of_fixes_supp fun b hb =>
      fix b (fun hB => Finset.disjoint_left.mp h.disjoint_w hB hb) (by simp [hb])
    have hh := h.smul Std.mt_equivariant ρ
    rw [e, e', ← mul_smul, ← mul_smul] at hh
    have hd := hf.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
    obtain ⟨hD, hC⟩ := Finset.disjoint_union_right.mp hd
    obtain ⟨m, hm, hem⟩ := move_realize (root := root) hw rfl hh hC
    let d : Config A X := ⟨(ρ * π) • s', m, c.known ∪ (B.map π.toEmbedding).map ρ.toEmbedding⟩
    have hstep : Step root c _ d := ⟨hm, hD, rfl⟩
    obtain ⟨_, _, hrun, hρ⟩ := ih (c := d) (ρ * π) (move_wf hw hm) rfl hem.symm
    exact ⟨_, _, .step hstep hrun, hρ⟩

theorem reaches_realize (hw : c.mem.WF) (hr : (Std.model A).Mt.PoolReaches c.pool c.mem.heap u w') :
    ∃ B d, Run root c B d ∧ ∃ π : FinPerm A, π • u = d.pool ∧ π • w' = d.mem.heap :=
  lift_reaches hr 1 hw (one_smul _ _) (one_smul _ _)

theorem faults_realize (hw : c.mem.WF) (hf : (Std.model A).Mt.PoolFaults c.pool c.mem.heap) :
    Faults root c := by
  obtain ⟨_, _, hr, hf⟩ := hf
  obtain ⟨B, d, hrun, π, e₁, e₂⟩ := reaches_realize (root := root) hw hr
  have hf' := (Machine.body_faults_iff.mpr hf).smul (Machine.withSched_equivariant Std.mt_equivariant) π
  rw [smul_body, e₁, e₂] at hf'
  exact ⟨B, d, hrun, Or.inl (Machine.body_faults_iff.mp hf')⟩

theorem faults_iff (hw : c.mem.WF)
    (hc : ∀ B e, Run root c B e → Current root e.pool e.mem) :
    Faults root c ↔ (Std.model A).Mt.withSched.Faults (SSA.run c.pool) c.mem.heap := by
  rw [Machine.faults_run_iff Std.mt_equivariant]
  exact ⟨faults_project hw hc, faults_realize hw⟩

theorem diverges_realize (hw : c.mem.WF)
    (hd : (Std.model A).Mt.withSched.Diverges (SSA.run c.pool) c.mem.heap) : Diverges root c := by
  refine ⟨fun d => d.mem.WF ∧ (Std.model A).Mt.withSched.Diverges (SSA.run d.pool) d.mem.heap,
    ⟨hw, hd⟩, ?_⟩
  rintro d ⟨hw, hd⟩
  rcases Machine.diverges_run_step Std.mt_equivariant hd (d.known ∪ supp d.mem.clock) with
    h | ⟨B, s, w, h, hf, hd'⟩
  · exact .inl h
  · obtain ⟨hD, hC⟩ := Finset.disjoint_union_right.mp hf
    obtain ⟨m, hm, he⟩ := move_realize (root := root) hw rfl h hC
    exact .inr ⟨B, ⟨s, m, d.known ∪ B⟩, ⟨hm, hD, rfl⟩, move_wf hw hm, he ▸ hd'⟩

theorem diverges_iff (hc : Certified root c) :
    Diverges root c ↔ (Std.model A).Mt.withSched.Diverges (SSA.run c.pool) c.mem.heap :=
  ⟨fun hd => Machine.diverges_of_poolDiverges Std.mt_equivariant (diverges_project hc hd),
    diverges_realize hc.1⟩

theorem exits_iff (hc : Certified root c) (o : Res A (X × Heap A)) :
    (∃ B x d, Exits root c B x d ∧ o = Res.mk B (x, d.mem.heap)) ↔
      (Std.model A).Mt.withSched.ExitsTo (SSA.run c.pool) c.mem.heap o := by
  constructor
  · rintro ⟨B, x, d, he, rfl⟩
    exact ⟨B, x, _, exits_project hc he, rfl⟩
  · intro he
    obtain ⟨_, _, _, hx, rfl⟩ := (Machine.exitsTo_run_iff Std.mt_equivariant).mp he
    exact exits_realize hc.1 hx

theorem out_eq (hc : Certified root c) :
    out root c = (Std.model A).Mt.withSched.out (SSA.run c.pool) c.mem.heap := by
  have hf := faults_iff hc.1 (fun _ _ hr => certified_current (run_certified hc hr))
  unfold out Machine.out
  by_cases h : Faults root c
  · rw [ite_eq_left h, ite_eq_left (hf.mp h)]
  rw [ite_eq_right h, ite_eq_right (mt hf.mpr h)]
  congr 1
  ext o
  cases o with
  | none => simpa using diverges_iff hc
  | some r => simpa [Machine.ExitsTo] using exits_iff hc r

end
end SSA.RAModelBridge.Proofs
