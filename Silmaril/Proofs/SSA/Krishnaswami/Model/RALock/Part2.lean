module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Part1.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RALock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

variable [Infinite 𝔸] {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

theorem proof_viewLock_determinate (I : HInv 𝔸 𝕍) (l : 𝔸) (s : Srt) (e : El s) :
    (viewLock I l s e).Determinate := by
  rintro w w₁ p₁ w₂ p₂ a₁ a₂ hj₁ hj₂ ⟨ha₁, σ, hΦ, hsc⟩ ⟨ha₂, σ', hΦ', hsc'⟩
  have hs₁ : Join w₁.1 p₁.1 w.1 := hj₁
  have hs₂ : Join w₂.1 p₂.1 w.1 := hj₂
  have hp : p₁ = p₂ := Subtype.ext (Store.ext_val (funext fun a =>
    SC.val_eq hsc hsc' (I.dom σ σ' hΦ hΦ') (fun _ _ h => Store.join_val (join_comm hs₁) h)
      (fun _ _ h => Store.join_val (join_comm hs₂) h) a))
  subst hp
  exact ⟨ha₁.trans ha₂.symm, join_cancel hj₁ hj₂⟩

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {Srt : Type}
  {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)] {X : Type} [Nominal 𝔸 X]

theorem proof_raLock_triple_withLock (I : HInv 𝔸 𝕍) (s : Srt) (e : El s) {l τ : 𝔸}
    {σ₁ : 𝔸 → Option 𝕍} {body : Tree (raLockSig 𝔸 𝕍 El).R X} {sb : Finset 𝔸}
    (hb : Supports (↑sb : Set 𝔸) body) {Qb : Set (X × WStore 𝔸 𝕍)} {sQb : Finset 𝔸}
    (hQb : Supports (↑sQb : Set 𝔸) Qb) {R : X → (𝔸 → Option 𝕍) → Prop} {sR : Finset 𝔸}
    (hR : ∀ π : FinPerm 𝔸, (∀ a ∈ sR, π a = a) → ∀ x σ, R x σ → R (π • x) (pm π σ))
    (hbody : ∀ σ₂, I.pred σ₂ →
      (raLockM 𝔸 𝕍 El).Triple body (scA l (hunion σ₁ σ₂)) Qb)
    (hpost : ∀ x h, (x, h) ∈ Qb → ∃ σ₁' σ₂', I.pred σ₂' ∧ (∀ y, σ₁' y = none ∨ σ₂' y = none) ∧
      h ∈ scA l (hunion σ₁' σ₂') ∧ R x σ₁') :
    (raLockM 𝔸 𝕍 El).Triple (withLock (viewLock I l s e) l τ body) (scA τ σ₁)
      {q | ∃ σ₁', R q.1.1 σ₁' ∧ q.2 ∈ scA q.1.2 σ₁'} := by
  have hE := raLockM_equivariant (𝔸 := 𝔸) (𝕍 := 𝕍) (El := El)
  have hW1 := RA.WStore.w1 (𝔸 := 𝔸) (𝕍 := 𝕍)
  have hQ : Supports (↑sR : Set 𝔸)
      {q : (X × 𝔸) × WStore 𝔸 𝕍 | ∃ σ₁', R q.1.1 σ₁' ∧ q.2 ∈ scA q.1.2 σ₁'} :=
    supports_set fun π hπ q hq => by
      obtain ⟨σ₁', h1, h2⟩ := hq
      exact ⟨pm π σ₁', hR π hπ _ _ h1, SC.smul π h2⟩
  intro h hh
  obtain ⟨s₁, hs₁⟩ := SC.exists_funSupports hh
  have hF := supports_scA hs₁ τ
  refine (Machine.Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_inhalePost (viewLock I l s e) hF) hQ (Machine.triple_take (viewLock I l s e) hF)
    fun a => ?_) h hh
  -- `join(l, τ)`
  rintro k ⟨p, f, ⟨-, σ₂, hΦ₂, hp⟩, hf, hj⟩
  obtain ⟨s₂, hs₂⟩ := SC.exists_funSupports hp
  refine (Machine.Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_snd_mem (supports_scA (funSupports_hunion hs₁ hs₂) l)) hQ
    (raLockM_triple raW_triple_sync) fun _ => ?_) k ⟨f, p, hf, hp, join_comm hj⟩
  -- the body
  refine Machine.Triple.bind hE hb hQb hQ (hbody σ₂ hΦ₂) fun (x : X) => ?_
  -- `fork(l)`
  intro k' hk'
  obtain ⟨σ₁', σ₂', hΦ', hsep, hsc, hRx⟩ := hpost x k' hk'
  obtain ⟨s₁', hs₁'⟩ : ∃ t : Finset 𝔸, FunSupports (↑t : Set 𝔸) σ₁' :=
    ⟨_, funSupports_of_dom fun y hy => SC.dom hsc fun e' => hy (hunion_none e').1⟩
  obtain ⟨s₂', hs₂'⟩ : ∃ t : Finset 𝔸, FunSupports (↑t : Set 𝔸) σ₂' :=
    ⟨_, funSupports_of_dom fun y hy => SC.dom hsc fun e' => hy (hunion_none e').2⟩
  refine (Machine.Triple.bind hE (Tree.supports_op (supp_supports _))
    (supports_unsyncPost hs₁' hs₂' l) hQ (raLockM_triple (raW_triple_unsync hsep))
    fun (n : 𝔸) => ?_) k' hsc
  -- `exhale`
  rintro k'' ⟨a', b', ha', hb', hj'⟩
  have hF₄ := supports_scA hs₁' n
  have hQ₄ : Supports (↑(insert n s₁' ∪ supp e) : Set 𝔸)
      {q : El s × WStore 𝔸 𝕍 | q.2 ∈ scA n σ₁' ∧ q.1 = e} :=
    supports_set fun π hπ q hq => ⟨Supports.smul_mem hF₄ (fun b hb => hπ b
      (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hb)))) hq.1, by
      show π • q.1 = e
      rw [hq.2]
      exact smul_eq_of_fixes_supp fun b hb => hπ b
        (Finset.mem_coe.2 (Finset.mem_union_right _ hb))⟩
  refine (Machine.Triple.bind hE (Tree.supports_op (supp_supports _)) hQ₄ hQ
    (Machine.Triple.withTake (triple_exhale (M₀ := raW 𝔸 𝕍) hW1
      (proof_viewLock_determinate I l s e) e hF₄).1) fun _ => ?_) k''
    ⟨b', a', ⟨rfl, σ₂', hΦ', hb'⟩, ha', join_comm hj'⟩
  exact Machine.Triple.ret hQ fun _ hk => ⟨σ₁', hRx, hk.1⟩

omit [Nominal 𝔸 X] in
theorem proof_acts_withLock (I : HInv 𝔸 𝕍) (s : Srt) (e : El s) (l τ : 𝔸)
    {body : Tree (raLockSig 𝔸 𝕍 El).R X} (hb : Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) body) :
    Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) (withLock (viewLock I l s e) l τ body) := by
  have hmem : ∀ a : (raSig 𝔸 𝕍).Act,
      Machine.Acts (Machine.TAct El (raW 𝔸 𝕍)) (memOp El a) := fun a =>
    Machine.Acts.op (Machine.TAct.base
      (ActSig.Act.mk (S := ghostSig 𝔸 (raSig 𝔸 𝕍) El (WStore 𝔸 𝕍)) (.inl a.kind) a.arg)
      (Machine.GAct.loc (Machine.GLocal.base a (raW_localAct a))))
  refine Machine.Acts.bind (Machine.Acts.op (Machine.TAct.take _)) fun _ => ?_
  refine Machine.Acts.bind (hmem _) fun _ => ?_
  refine Machine.Acts.bind hb fun x => ?_
  refine Machine.Acts.bind (hmem _) fun n => ?_
  refine Machine.Acts.bind (Machine.Acts.op (Machine.TAct.base
    (ActSig.Act.mk (S := ghostSig 𝔸 (raSig 𝔸 𝕍) El (WStore 𝔸 𝕍)) (.inr (.exhale s))
      (viewLock I l s e))
    (Machine.GAct.loc (Machine.GLocal.exhale _ (proof_viewLock_determinate I l s e))))) fun _ => ?_
  exact Machine.Acts.ret _ _

theorem proof_raLock_write_read (s : Srt) (e : El s) {l τ x : 𝔸} (v : 𝕍) {σ₁ : 𝔸 → Option 𝕍}
    {s₁ : Finset 𝔸} (hs₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (hx₁ : σ₁ x = none) :
    (raLockM 𝔸 𝕍 El).Triple
      (withLock (viewLock (cellInv x) l s e) l τ
        (Tree.bind (memOp El (⟨RKind.write, (l, x, v)⟩ : (raSig 𝔸 𝕍).Act)) fun _ =>
          memOp El (⟨RKind.read, (l, x)⟩ : (raSig 𝔸 𝕍).Act)))
      (scA τ σ₁) {q | ∃ σ₁', (q.1.1 = v ∧ σ₁' = σ₁) ∧ q.2 ∈ scA q.1.2 σ₁'} := by
  have hE := raLockM_equivariant (𝔸 := 𝔸) (𝕍 := 𝕍) (El := El)
  let Qb : Set (𝕍 × WStore 𝔸 𝕍) :=
    {q | q.1 = v ∧ ∃ σ₂, (cellInv (𝕍 := 𝕍) x).pred σ₂ ∧ q.2 ∈ scA l (hunion σ₁ σ₂)}
  have hQb : Supports (↑(insert l (s₁ ∪ {x}) ∪ supp v) : Set 𝔸) Qb :=
    supports_set fun π hπ q hq => by
      obtain ⟨hv, σ₂, hΦ, hsc⟩ := hq
      have hπs : ∀ a ∈ (↑s₁ : Set 𝔸), π a = a := fun a ha => hπ a (by simp [Finset.mem_coe.1 ha])
      refine ⟨?_, pm π σ₂, (cellInv x).smul π (fun a ha => hπ a (by
        rw [Finset.mem_singleton.1 ha]; simp)) σ₂ hΦ, ?_⟩
      · show π • q.1 = v
        rw [hv]
        exact smul_eq_of_fixes_supp fun a ha => hπ a (by simp [ha])
      · have h1 := SC.smul π hsc
        have h2 : (fun y => π • hunion σ₁ σ₂ (π⁻¹ y)) = hunion σ₁ (pm π σ₂) := by
          show pm π (hunion σ₁ σ₂) = _
          rw [pm_hunion, pm_fix hs₁ hπs]
        rw [h2, hπ l (by simp)] at h1
        exact h1
  obtain ⟨t₁, ht₁⟩ := exists_supports_memOp (El := El)
    (⟨RKind.write, (l, x, v)⟩ : (raSig 𝔸 𝕍).Act)
  obtain ⟨t₂, ht₂⟩ := exists_supports_memOp (El := El) (⟨RKind.read, (l, x)⟩ : (raSig 𝔸 𝕍).Act)
  have hb : Supports (↑(t₁ ∪ t₂) : Set 𝔸)
      (Tree.bind (memOp El (⟨RKind.write, (l, x, v)⟩ : (raSig 𝔸 𝕍).Act)) fun _ =>
        memOp El (⟨RKind.read, (l, x)⟩ : (raSig 𝔸 𝕍).Act)) := by
    rw [Finset.coe_union]
    exact Tree.supports_bind ht₁ fun π hπ _ => ht₂ π hπ
  refine proof_raLock_triple_withLock (cellInv x) s e hb hQb
    (R := fun r σ => r = v ∧ σ = σ₁) (sR := supp v ∪ s₁)
    (fun π hπ r σ hr => ⟨by
      rw [hr.1]
      exact smul_eq_of_fixes_supp fun a ha => hπ a (Finset.mem_union_left _ ha), by
      rw [hr.2]
      exact pm_fix hs₁ fun a ha => hπ a (Finset.mem_union_right _ (Finset.mem_coe.1 ha))⟩)
    (fun σ₂ hΦ₂ => ?_) (fun r h hq => ?_)
  · intro h hh
    have hx₂ : σ₂ x ≠ none := (hΦ₂ x).2 rfl
    obtain ⟨s₂, hs₂⟩ : ∃ t : Finset 𝔸, FunSupports (↑t : Set 𝔸) σ₂ :=
      ⟨_, funSupports_of_dom fun y hy => SC.dom hh fun e' => hy (hunion_none e').2⟩
    have hsu := funSupports_upd (funSupports_hunion hs₁ hs₂) x v
    refine (Machine.Triple.bind hE (Tree.supports_op (supp_supports _))
      (supports_snd_mem (supports_scA hsu l)) hQb
      (raLockM_triple (raW_triple_write v (by rw [hunion_right hx₁]; exact hx₂))) fun _ => ?_) h hh
    refine Machine.Triple.conseq hE (supports_eq_and (supports_scA hsu l) v) hQb
      (raLockM_triple (raW_triple_read (upd_self _ _ _))) (le_refl _) fun q hq => ?_
    refine ⟨hq.1, upd σ₂ x (some v), fun y => ?_, ?_⟩
    · by_cases ey : y = x
      · rw [ey, upd_self]
        simp
      · rw [upd_ne _ _ ey]
        exact hΦ₂ y
    · have := hq.2
      rwa [upd_hunion_right hx₁] at this
  · obtain ⟨hv, σ₂, hΦ, hsc⟩ := hq
    refine ⟨σ₁, σ₂, hΦ, fun y => ?_, hsc, hv, rfl⟩
    by_cases ey : y = x
    · exact Or.inl (ey ▸ hx₁)
    · right
      by_contra hn
      exact ey ((hΦ y).1 hn)

end SSA
