module

public import Silmaril.SSA.Krishnaswami.Model.RAModel.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAModel.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸]

namespace RA

omit [Infinite 𝔸] in
theorem proof_supports_scA {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍} (hσ : FunSupports (↑s : Set 𝔸) σ)
    (τ : 𝔸) : Supports (↑(insert τ s) : Set 𝔸) (scA (𝕍 := 𝕍) τ σ) :=
  supports_set fun π hπ x hx => by
    have h1 : SC (π • x.1) (π τ) σ :=
      SC.smul_fix hσ (fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])) hx
    rwa [hπ τ (by simp)] at h1

end RA

theorem proof_raW_triple {a : (raSig 𝔸 𝕍).Act} {P : Set (WStore 𝔸 𝕍)}
    {Q : Set ((raSig 𝔸 𝕍).R a × WStore 𝔸 𝕍)} {sQ : Finset 𝔸} (hQ : Supports (↑sQ : Set 𝔸) Q)
    (H : ∀ x ∈ P, (raMachine 𝔸 𝕍).step a x.1 ≠ none ∧
      ∀ (O : Set (Res 𝔸 ((raSig 𝔸 𝕍).Ret a.kind × Store 𝔸 𝕍))) (B : Finset 𝔸)
        (b : (raSig 𝔸 𝕍).Ret a.kind) (h' : WStore 𝔸 𝕍),
        (raMachine 𝔸 𝕍).step a x.1 = some O → Res.mk B (b, h'.1) ∈ O → B ⊆ supp (b, h'.1) →
        Disjoint B (supp a) → Disjoint B (supp x.1) → (b, h') ∈ Q) :
    (raW 𝔸 𝕍).Triple (Tree.op a) P Q :=
  Machine.LocalAct.triple RA.WStore.w1 (raW_localAct a) hQ fun x hx => by
    obtain ⟨h0, Hx⟩ := H x hx
    refine ⟨Machine.sub_step_ne_none.2 h0, fun O B b h' hstep hmem hsub hda hdw => ?_⟩
    obtain ⟨O₀, hstep₀, rfl⟩ := Machine.sub_step_eq hstep
    exact Hx O₀ B b h' hstep₀ (Machine.mem_subSet.1 hmem)
      (by rw [← (wfInv 𝔸 𝕍).supp_pair]; exact hsub) hda
      (by rw [← (wfInv 𝔸 𝕍).supp_val]; exact hdw)

theorem proof_raW_triple_read {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} {v : 𝕍} (hx : σ x = some v) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.read, (τ, x)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.1 = v ∧ q.2 ∈ scA τ σ} := by
  intro h hh
  obtain ⟨s, hs⟩ := SC.exists_funSupports hh
  refine proof_raW_triple (supports_eq_and (proof_supports_scA hs τ) v)
    (fun y hy => ⟨?_, fun O B b h' hstep hmem hsub _ _ => ?_⟩) h hh
  · rw [RA.read_ne_none_iff]
    obtain ⟨V, e, hτ, hall⟩ := hy
    have hne : x ≠ τ := fun e' => by
      rw [e', hτ] at hx
      cases hx
    rcases hall x hne with ⟨h0, -⟩ | ⟨v', H, Vm, -, eH, -, hmsg⟩
    · rw [h0] at hx
      cases hx
    · exact ⟨V, H, V.ts x, _, e, eH, le_refl _, hmsg⟩
  · rw [RA.step_read] at hstep
    obtain ⟨-, hR⟩ := relStep_mem hstep hmem hsub
    obtain ⟨hb, hsc⟩ := SC.read y.2 hy hR
    exact ⟨Option.some.inj (hb.symm.trans hx), hsc⟩

theorem proof_raW_triple_write {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} (v : 𝕍) (hx : σ x ≠ none) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.write, (τ, x, v)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.2 ∈ scA τ (upd σ x (some v))} := by
  intro h hh
  obtain ⟨s, hs⟩ := SC.exists_funSupports hh
  refine proof_raW_triple (supports_snd_mem (proof_supports_scA (funSupports_upd hs x v) τ))
    (fun y hy => ⟨?_, fun O B b h' hstep hmem hsub _ _ => ?_⟩) h hh
  · rw [RA.write_ne_none_iff]
    obtain ⟨V, e, hτ, hall⟩ := hy
    have hne : x ≠ τ := fun e' => hx (e' ▸ hτ)
    rcases hall x hne with ⟨h0, -⟩ | ⟨v', H, Vm, -, eH, -⟩
    · exact (hx h0).elim
    · exact ⟨V, H, e, eH⟩
  · rw [RA.step_write] at hstep
    obtain ⟨-, hR⟩ := relStep_mem hstep hmem hsub
    exact SC.write hy hR

theorem proof_raW_triple_cas {τ x : 𝔸} {σ : 𝔸 → Option 𝕍} {u : 𝕍} (v v' : 𝕍) (hx : σ x = some u) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.cas, (τ, x, v, v')⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | (q.1 = false ∧ u ≠ v ∧ q.2 ∈ scA τ σ) ∨
        (q.1 = true ∧ u = v ∧ q.2 ∈ scA τ (upd σ x (some v')))} := by
  intro h hh
  obtain ⟨s, hs⟩ := SC.exists_funSupports hh
  have hQ : Supports (↑(insert τ s ∪ insert τ (s ∪ {x} ∪ supp v')) : Set 𝔸)
      {q : Bool × WStore 𝔸 𝕍 | (q.1 = false ∧ u ≠ v ∧ q.2 ∈ scA τ σ) ∨
        (q.1 = true ∧ u = v ∧ q.2 ∈ scA τ (upd σ x (some v')))} :=
    supports_set fun π hπ q hq => by
      rcases hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1, h2, Supports.smul_mem (proof_supports_scA hs τ) (fun a ha =>
          hπ a (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 ha)))) h3⟩
      · exact Or.inr ⟨h1, h2, Supports.smul_mem (proof_supports_scA (funSupports_upd hs x v') τ)
          (fun a ha => hπ a (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_coe.1 ha))))
          h3⟩
  refine proof_raW_triple hQ (fun y hy => ⟨?_, fun O B b h' hstep hmem hsub _ _ => ?_⟩) h hh
  · rw [RA.cas_ne_none_iff]
    obtain ⟨V, e, hτ, hall⟩ := hy
    have hne : x ≠ τ := fun e' => by
      rw [e', hτ] at hx
      cases hx
    rcases hall x hne with ⟨h0, -⟩ | ⟨v', H, Vm, -, eH, -, hmsg⟩
    · rw [h0] at hx
      cases hx
    · exact ⟨V, H, V.ts x, _, e, eH, le_refl _, hmsg⟩
  · rw [RA.step_cas] at hstep
    obtain ⟨-, hR⟩ := relStep_mem hstep hmem hsub
    obtain ⟨u', hu', hcase⟩ := SC.cas y.2 hy hR
    obtain rfl : u' = u := Option.some.inj (hu'.symm.trans hx)
    exact hcase

theorem proof_raW_triple_alloc {τ : 𝔸} {σ : 𝔸 → Option 𝕍} (v : 𝕍) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.alloc, (τ, v)⟩ : (raSig 𝔸 𝕍).Act)) (scA τ σ)
      {q | q.2 ∈ scA τ (upd σ q.1 (some v))} := by
  intro h hh
  obtain ⟨s, hs⟩ := SC.exists_funSupports hh
  have hQ : Supports (↑(insert τ s ∪ supp v) : Set 𝔸)
      {q : 𝔸 × WStore 𝔸 𝕍 | q.2 ∈ scA τ (upd σ q.1 (some v))} :=
    supports_set fun π hπ q hq => by
      have hs' : ∀ a ∈ (↑s : Set 𝔸), π a = a := fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])
      have hv : π • v = v := smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
      have h1 := SC.smul π hq
      rw [hπ τ (by simp)] at h1
      have e : (fun y => π • upd σ q.1 (some v) (π⁻¹ y)) = upd σ (π q.1) (some v) := funext fun y => by
        by_cases e' : y = π q.1
        · rw [e', upd_self]
          show π • upd σ q.1 (some v) (π⁻¹ (π q.1)) = _
          rw [FinPerm.inv_apply_self, upd_self, Option.smul_some, hv]
        · have e'' : π⁻¹ y ≠ q.1 := fun h => e' (by rw [← h, FinPerm.apply_inv_self])
          rw [upd_ne _ _ e']
          show π • upd σ q.1 (some v) (π⁻¹ y) = _
          rw [upd_ne _ _ e'', hs π hs' (π⁻¹ y)]
          show σ (π (π⁻¹ y)) = σ y
          rw [FinPerm.apply_inv_self]
      rw [e] at h1
      exact h1
  refine proof_raW_triple hQ (fun y hy => ⟨?_, fun O B b h' hstep hmem hsub hda hdw => ?_⟩) h hh
  · rw [RA.alloc_ne_none_iff]
    obtain ⟨V, e, -⟩ := hy
    exact ⟨V, e⟩
  · rw [RA.step_alloc] at hstep
    have hdv : Disjoint B (supp v) := hda.mono_right (supp_val_subset_alloc τ v)
    obtain ⟨c, c', ec, ef, -, hb, -, hw'⟩ := newStep_mem
      (fun c c' π hf hc hπ => allocF_fix hf hc (smul_eq_of_fixes_supp (𝔸 := 𝔸) hπ)) hstep hmem hsub hdw hdv
    obtain ⟨V, e, hτ, hall⟩ := id hy
    obtain rfl : c = .view V := Option.some.inj (ec.symm.trans e)
    obtain rfl : Cell.hist (Hist.empty.add 0 (v, V)) = c' := Option.some.inj ef
    have hbτ : b ≠ τ := fun e' => hb (e' ▸ Store.mem_supp_of_val e)
    show SC h'.1 τ (upd σ b (some v))
    rw [hw']
    refine ⟨V, by rw [Store.put_val_ne _ _ (Ne.symm hbτ)]; exact e,
      by rw [upd_ne _ _ (Ne.symm hbτ)]; exact hτ, fun z hz => ?_⟩
    by_cases ez : z = b
    · right
      rw [ez, Store.put_val_self, upd_self, hasView_ts_zero e rfl hb]
      refine ⟨v, _, V, rfl, rfl, ⟨by rw [Hist.add_msg_self]; exact Option.some_ne_none _,
        fun t' ht' => ?_⟩, Hist.add_msg_self _ _ _⟩
      rw [Hist.add_msg] at ht'
      by_cases e' : t' = 0
      · exact Nat.le_of_eq e'
      · rw [ifn e'] at ht'
        exact (ht' rfl).elim
    · rw [Store.put_val_ne _ _ ez, upd_ne _ _ ez]
      exact hall z hz

theorem proof_raW_triple_sync {τ l : 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍} :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.join, (l, τ)⟩ : (raSig 𝔸 𝕍).Act))
      (star (scA τ σ₁) (scA l σ₂)) {q | q.2 ∈ scA l (hunion σ₁ σ₂)} := by
  intro h hh
  obtain ⟨h₁, h₂, hh₁, hh₂, -⟩ := id hh
  obtain ⟨s₁, hs₁⟩ := SC.exists_funSupports hh₁
  obtain ⟨s₂, hs₂⟩ := SC.exists_funSupports hh₂
  refine proof_raW_triple (supports_snd_mem (proof_supports_scA (funSupports_hunion hs₁ hs₂) l))
    (fun y hy => ?_) h hh
  obtain ⟨y₁, y₂, hy₁, hy₂, hjy⟩ := hy
  have hjs : Join y₁.1 y₂.1 y.1 := hjy
  refine ⟨?_, fun O B b h' hstep hmem hsub _ _ => ?_⟩
  · rw [RA.join_ne_none_iff]
    obtain ⟨V₁, e₁, -⟩ := id hy₁
    obtain ⟨V₂, e₂, -⟩ := id hy₂
    refine ⟨fun e => ?_, V₂, V₁, Store.join_val (join_comm hjs) e₂, Store.join_val hjs e₁⟩
    have h0 := Store.join_none hjs (a := τ) (by rw [e₁]; exact Option.some_ne_none _)
    rw [← e, e₂] at h0
    cases h0
  · rw [RA.step_join] at hstep
    obtain ⟨-, hR⟩ := relStep_mem hstep hmem hsub
    exact SC.sync y.2 hjs hy₁ hy₂ hR

theorem proof_raW_triple_unsync {l : 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hsep : ∀ y, σ₁ y = none ∨ σ₂ y = none) :
    (raW 𝔸 𝕍).Triple (Tree.op (⟨RKind.fork, l⟩ : (raSig 𝔸 𝕍).Act)) (scA l (hunion σ₁ σ₂))
      {q | q.2 ∈ star (scA q.1 σ₁) (scA l σ₂)} := by
  intro h hh
  have hd₁ : ∀ y, σ₁ y ≠ none → y ∈ supp (𝔸 := 𝔸) h.1 := fun y hy =>
    SC.dom hh fun e => hy (hunion_none e).1
  have hd₂ : ∀ y, σ₂ y ≠ none → y ∈ supp (𝔸 := 𝔸) h.1 := fun y hy =>
    SC.dom hh fun e => hy (hunion_none e).2
  obtain ⟨s₁, hs₁⟩ : ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) σ₁ := ⟨_, funSupports_of_dom hd₁⟩
  obtain ⟨s₂, hs₂⟩ : ∃ s : Finset 𝔸, FunSupports (↑s : Set 𝔸) σ₂ := ⟨_, funSupports_of_dom hd₂⟩
  have hQ : Supports (↑(s₁ ∪ insert l s₂) : Set 𝔸)
      {q : 𝔸 × WStore 𝔸 𝕍 | q.2 ∈ star (scA q.1 σ₁) (scA l σ₂)} :=
    supports_set fun π hπ q hq => by
      obtain ⟨a, b, ha, hb, hj⟩ := hq
      refine ⟨π • a, π • b, ?_, ?_, NomSepAlg.join_smul π hj⟩
      · exact SC.smul_fix hs₁ (fun n hn => hπ n (Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_coe.1 hn)))) ha
      · exact Supports.smul_mem (proof_supports_scA hs₂ l) (fun n hn => hπ n (Finset.mem_coe.2
          (Finset.mem_union_right _ (Finset.mem_coe.1 hn)))) hb
  refine proof_raW_triple hQ (fun y hy => ⟨?_, fun O B b h' hstep hmem hsub _ hdw => ?_⟩) h hh
  · rw [RA.fork_ne_none_iff]
    obtain ⟨V, e, -⟩ := hy
    exact ⟨V, e⟩
  · rw [RA.step_fork] at hstep
    obtain ⟨c, c', ec, ef, -, hb, -, hw'⟩ := newStep_mem
      (fun c c' π hf hc _ => forkF_fix hf hc) hstep hmem hsub hdw (Finset.disjoint_empty_right _)
    obtain ⟨V, e, -⟩ := id hy
    obtain rfl : c = .view V := Option.some.inj (ec.symm.trans e)
    obtain rfl : Cell.view V = c' := Option.some.inj ef
    obtain ⟨hA, hB, hj, hsA, hsB⟩ := SC.split hsep hy e (Store.val_eq_none hb)
    rw [← hw'] at hj
    have hj' : Join hA hB h'.1 := hj
    exact ⟨⟨hA, WF.down h'.2 hj'⟩, ⟨hB, WF.down h'.2 (join_comm hj')⟩, hsA, hsB, hj'⟩

end SSA
