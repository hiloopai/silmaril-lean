module

public import Silmaril.SSA.Krishnaswami.Model.RALock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RALock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

section Acts

universe u

variable {S : ActSig.{u}} {X : Type u}

/-- The alternate proof in `Model/RALock`. The public theorem comes from `Par/ActsLoop`. -/
theorem Machine.Acts.proof_op_lock {𝒜 : S.Act → Prop} {a : S.Act} (ha : 𝒜 a) :
    Machine.Acts 𝒜 (Tree.op a : Tree S.R (S.R a)) := by
  refine ⟨fun c => c = Tree.op a ∨ ∃ r, c = Tree.ret r, Or.inl rfl, ?_⟩
  rintro c a' κ (rfl | ⟨r, rfl⟩) e
  · obtain rfl := Tree.node_act_inj e
    obtain rfl := Tree.node_inj e
    exact ⟨ha, fun r => Or.inr ⟨r, rfl⟩⟩
  · exact (Tree.ret_ne_node r a' κ e).elim

end Acts

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

theorem proof_pm_fix {π : FinPerm 𝔸} {s : Finset 𝔸} {σ : 𝔸 → Option 𝕍}
    (hσ : FunSupports (↑s : Set 𝔸) σ) (hπ : ∀ a ∈ (↑s : Set 𝔸), π a = a) : pm π σ = σ :=
  funext fun y => by
    show π • σ (π⁻¹ y) = σ y
    rw [hσ π hπ (π⁻¹ y)]
    show σ (π (π⁻¹ y)) = σ y
    rw [FinPerm.apply_inv_self]

omit [DecidableEq 𝔸] [Nominal 𝔸 𝕍] in
theorem SC.proof_val_eq {p₁ p₂ w : Store 𝔸 𝕍} {l : 𝔸} {σ σ' : 𝔸 → Option 𝕍} (h₁ : SC p₁ l σ)
    (h₂ : SC p₂ l σ') (hd : ∀ y, σ y = none ↔ σ' y = none)
    (le₁ : ∀ a c, p₁.val a = some c → w.val a = some c)
    (le₂ : ∀ a c, p₂.val a = some c → w.val a = some c) (a : 𝔸) : p₁.val a = p₂.val a := by
  obtain ⟨V, e, hl, hall⟩ := h₁
  obtain ⟨V', e', hl', hall'⟩ := h₂
  by_cases ha : a = l
  · rw [ha, e, e']
    exact (le₁ l _ e).symm.trans (le₂ l _ e')
  · rcases hall a ha with ⟨h0, h0'⟩ | ⟨v, H, Vm, hσ, eH, -⟩
    · rcases hall' a ha with ⟨-, h1'⟩ | ⟨v', H', Vm', hσ', -⟩
      · rw [h0', h1']
      · rw [(hd a).1 h0] at hσ'
        cases hσ'
    · rcases hall' a ha with ⟨h1, -⟩ | ⟨v', H', Vm', -, eH', -⟩
      · rw [(hd a).2 h1] at hσ
        cases hσ
      · rw [eH, eH']
        exact (le₁ a _ eH).symm.trans (le₂ a _ eH')

omit [DecidableEq 𝔸] in
theorem proof_cellInv_smul (x : 𝔸) (π : FinPerm 𝔸) (hπ : ∀ a ∈ ({x} : Finset 𝔸), π a = a)
    (σ : 𝔸 → Option 𝕍) (hσ : ∀ y, σ y ≠ none ↔ y = x) (y : 𝔸) :
    pm π σ y ≠ none ↔ y = x := by
  have hx : π⁻¹ x = x := inv_fix (hπ x (by simp))
  have h1 : pm π σ y ≠ none ↔ σ (π⁻¹ y) ≠ none := by
    show π • σ (π⁻¹ y) ≠ none ↔ _
    cases σ (π⁻¹ y) <;> simp
  rw [h1, hσ]
  constructor
  · intro h
    rw [← FinPerm.apply_inv_self π y, h, hπ x (by simp)]
  · intro h
    rw [h, hx]

variable [Infinite 𝔸] {Srt : Type} {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)]

theorem proof_viewSat_smul (I : HInv 𝔸 𝕍) (l : 𝔸) {s : Srt} (e : El s) {ρ : FinPerm 𝔸}
    (hρ : ∀ n ∈ (↑(insert l I.s ∪ supp e) : Set 𝔸), ρ n = n) {a : El s} {p : WStore 𝔸 𝕍}
    (hp : p ∈ viewSat I l e a) : ρ • p ∈ viewSat I l e (ρ • a) := by
  obtain ⟨ha, σ, hΦ, hsc⟩ := hp
  refine ⟨?_, pm ρ σ, I.smul ρ (fun n hn => hρ n (by simp [hn])) σ hΦ, ?_⟩
  · rw [ha]
    exact smul_eq_of_fixes_supp fun n hn => hρ n (by simp [hn])
  · have h1 := hsc.smul ρ
    rwa [hρ l (by simp)] at h1

theorem proof_viewSat_supports (I : HInv 𝔸 𝕍) (l : 𝔸) {s : Srt} (e : El s) :
    FunSupports (↑(insert l I.s ∪ supp e) : Set 𝔸) (viewSat I l e) := by
  intro π hπ a
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hp
    have := proof_viewSat_smul I l e hπ hp
    rwa [smul_inv_smul] at this
  · intro hp
    have := proof_viewSat_smul I l e (ρ := π⁻¹) (fun n hn => inv_fix (hπ n hn)) hp
    rwa [inv_smul_smul] at this

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍] [Infinite 𝔸] {Srt : Type}
  {El : Srt → Type} [∀ s, Nominal 𝔸 (El s)] {X : Type} [Nominal 𝔸 X]

omit [Infinite 𝔸] in
theorem proof_supports_unsyncPost {s₁ s₂ : Finset 𝔸} {σ₁ σ₂ : 𝔸 → Option 𝕍}
    (hs₁ : FunSupports (↑s₁ : Set 𝔸) σ₁) (hs₂ : FunSupports (↑s₂ : Set 𝔸) σ₂) (l : 𝔸) :
    Supports (↑(s₁ ∪ insert l s₂) : Set 𝔸)
      {q : 𝔸 × WStore 𝔸 𝕍 | q.2 ∈ star (scA q.1 σ₁) (scA l σ₂)} :=
  supports_set fun π hπ q hq => by
    obtain ⟨a, b, ha, hb, hj⟩ := hq
    refine ⟨π • a, π • b, ?_, ?_, NomSepAlg.join_smul π hj⟩
    · exact SC.smul_fix hs₁ (fun n hn => hπ n (Finset.mem_coe.2 (Finset.mem_union_left _
        (Finset.mem_coe.1 hn)))) ha
    · exact Supports.smul_mem (supports_scA hs₂ l) (fun n hn => hπ n (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_coe.1 hn)))) hb

namespace RA

omit [Nominal 𝔸 𝕍] [Infinite 𝔸] in
theorem proof_upd_hunion_right {σ₁ σ₂ : 𝔸 → Option 𝕍} {x : 𝔸} (hx : σ₁ x = none) (o : Option 𝕍) :
    upd (hunion σ₁ σ₂) x o = hunion σ₁ (upd σ₂ x o) :=
  funext fun y => by
    by_cases e : y = x
    · rw [e, upd_self, hunion_right hx, upd_self]
    · rw [upd_ne _ _ e, hunion_apply, hunion_apply, upd_ne _ _ e]

end RA

end SSA
