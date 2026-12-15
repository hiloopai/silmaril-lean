module

public import Silmaril.SSA.Krishnaswami.Thread.Held.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Held.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

section Defs

variable {𝔸 : Type u} {W : Type u} {Fml : Type u} {lvl : Fml → ℕ} {p p' p'' : Part 𝔸 W Fml}
  {O : Finset ℕ} {ℓ : 𝔸} {c : LCell Fml}

theorem HeldLe.proof_trans (h₁ : HeldLe p'' p') (h₂ : HeldLe p' p) : HeldLe p'' p := by
  intro ℓ c'' h hh
  obtain ⟨c', k', kh', e'⟩ := h₁ ℓ c'' h hh
  obtain ⟨c, k, kh, e⟩ := h₂ ℓ c' k' kh'
  exact ⟨c, k, kh, e.trans e'⟩

theorem HeldInv.proof_of_le (hle : HeldLe p' p) (hI : HeldInv lvl p O) : HeldInv lvl p' O := by
  refine ⟨fun ℓ c h hh => ?_, fun ℓ₁ ℓ₂ c₁ c₂ h₁ h₂ hh₁ hh₂ e => ?_⟩
  · obtain ⟨d, k, kh, ke⟩ := hle ℓ c h hh
    rw [← ke]
    exact hI.1 ℓ d k kh
  · obtain ⟨d₁, k₁, kh₁, ke₁⟩ := hle ℓ₁ c₁ h₁ hh₁
    obtain ⟨d₂, k₂, kh₂, ke₂⟩ := hle ℓ₂ c₂ h₂ hh₂
    exact hI.2 ℓ₁ ℓ₂ d₁ d₂ k₁ k₂ kh₁ kh₂ (by rw [ke₁, ke₂]; exact e)

theorem NoHeld.proof_of_heldLe (hle : HeldLe p' p) (h : NoHeld p) : NoHeld p' := by
  intro ℓ c' k
  cases hh : c'.held
  · rfl
  · obtain ⟨c, kc, kh, -⟩ := hle ℓ c' k hh
    rw [h ℓ c kc] at kh
    exact (Bool.false_ne_true kh).elim

theorem NoHeld.proof_heldInv (h : NoHeld p) : HeldInv lvl p O := by
  refine ⟨fun ℓ c k kh => ?_, fun ℓ₁ ℓ₂ c₁ c₂ k₁ _ kh₁ _ _ => ?_⟩
  · rw [h ℓ c k] at kh
    exact (Bool.false_ne_true kh).elim
  · rw [h ℓ₁ c₁ k₁] at kh₁
    exact (Bool.false_ne_true kh₁).elim

theorem HeldInv.proof_noHeld (hI : HeldInv lvl p ∅) : NoHeld p := by
  intro ℓ c k
  cases hh : c.held
  · rfl
  · exact absurd (hI.1 ℓ c k hh) (Finset.notMem_empty _)

end Defs

section Join

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {lvl : Fml → ℕ} {p q z p₀ p₁ p' : Part 𝔸 W Fml} {O : Finset ℕ} {ℓ ℓ' a : 𝔸}
  {c cl : LCell Fml} {Q : Fml}

theorem proof_held_of_join (hj : Join p q z) (h : z.2.2.1.val ℓ = some c) (hh : c.held = true) :
    (∃ c', p.2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml) ∨
      ∃ c', q.2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml := by
  have h3 := (part_join_iff.1 hj).2.2.1
  rcases Option.eq_none_or_eq_some (p.2.2.1.val ℓ) with hp | ⟨x, hp⟩
  · rw [FMap.join_val_left_none h3 hp] at h
    exact Or.inr ⟨c, h, hh, rfl⟩
  rcases Option.eq_none_or_eq_some (q.2.2.1.val ℓ) with hq | ⟨y, hq⟩
  · rw [FMap.join_val_right_none h3 hq] at h
    exact Or.inl ⟨c, h, hh, rfl⟩
  obtain ⟨cz, hc, e⟩ := FMap.join_val_some h3 hp hq
  obtain rfl : c = cz := Option.some.inj (h.symm.trans e)
  obtain ⟨k1, k2, -, -, k5⟩ := LCell.cjoin_iff.1 hc
  rw [k5, Bool.or_eq_true] at hh
  rcases hh with hx | hy
  · exact Or.inl ⟨x, hp, hx, k2.symm⟩
  · exact Or.inr ⟨y, hq, hy, k1.symm.trans k2.symm⟩

theorem HeldLe.proof_of_join_left (hj : Join p q z) : HeldLe p z := by
  intro ℓ c' h hh
  have h3 := (part_join_iff.1 hj).2.2.1
  rcases Option.eq_none_or_eq_some (q.2.2.1.val ℓ) with hq | ⟨y, hq⟩
  · exact ⟨c', (FMap.join_val_right_none h3 hq).trans h, hh, rfl⟩
  · obtain ⟨cz, hc, e⟩ := FMap.join_val_some h3 h hq
    obtain ⟨-, k2, -, -, k5⟩ := LCell.cjoin_iff.1 hc
    exact ⟨cz, e, by rw [k5, hh, Bool.true_or], k2⟩

theorem HeldLe.proof_of_join_right (hj : Join p q z) : HeldLe q z :=
  HeldLe.proof_of_join_left (join_comm hj)

theorem HeldLe.proof_of_sub (h : Sub p z) : HeldLe p z := by
  obtain ⟨r, hr⟩ := h
  exact HeldLe.proof_of_join_right hr

theorem proof_heldLe_of_join_noHeld (hj : Join p q z) (hq : NoHeld q) : HeldLe z p := by
  intro ℓ c h hh
  rcases proof_held_of_join hj h hh with hp | ⟨c', k, kh, -⟩
  · exact hp
  · rw [hq ℓ c' k] at kh
    exact (Bool.false_ne_true kh).elim

theorem proof_noHeld_emp : NoHeld (emp : Part 𝔸 W Fml) := by
  intro ℓ c h
  have h' : (none : Option (LCell Fml)) = some c := h
  cases h'

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_noHeld_cell_iff : NoHeld (cell W ℓ c) ↔ c.held = false := by
  refine ⟨fun h => h ℓ c (FMap.val_single_self ℓ c), fun h ℓ' c' k => ?_⟩
  by_cases hl : ℓ' = ℓ
  · rw [hl, show (cell W ℓ c).2.2.1.val ℓ = some c from FMap.val_single_self ℓ c] at k
    obtain rfl := Option.some.inj k
    exact h
  · rw [show (cell W ℓ c).2.2.1.val ℓ' = none from FMap.val_single_of_ne hl c] at k
    cases k

theorem BigJoin.proof_held {ι : Type*} [DecidableEq ι] {f : ι → Part 𝔸 W Fml} {s : Finset ι}
    {x : Part 𝔸 W Fml} (hx : BigJoin f s x) (h : x.2.2.1.val ℓ = some c) (hh : c.held = true) :
    ∃ i ∈ s, ∃ c', (f i).2.2.1.val ℓ = some c' ∧ c'.held = true ∧ c'.fml = c.fml := by
  induction hx generalizing c with
  | empty => exact absurd hh (by rw [proof_noHeld_emp ℓ c h]; exact Bool.false_ne_true)
  | @insert i s r x _ _ hj ih =>
    rcases proof_held_of_join hj h hh with ⟨c', k, kh, e⟩ | ⟨c', k, kh, e⟩
    · exact ⟨i, Finset.mem_insert_self i s, c', k, kh, e⟩
    · obtain ⟨j, hjs, c'', k', kh', e'⟩ := ih k kh
      exact ⟨j, Finset.mem_insert_of_mem hjs, c'', k', kh', e'.trans e⟩

theorem proof_join_cell_val_of_ne (hj : Join p₀ (cell W ℓ cl) p) (hl : ℓ' ≠ ℓ) :
    p.2.2.1.val ℓ' = p₀.2.2.1.val ℓ' :=
  FMap.join_val_right_none (part_join_iff.1 hj).2.2.1 (FMap.val_single_of_ne hl cl)

theorem proof_join_cell_fml (hj : Join p₀ (cell W ℓ cl) p) (h : p.2.2.1.val ℓ = some c) :
    c.fml = cl.fml := by
  obtain ⟨cz, e, hc⟩ := cell_sub (Sub.of_join_right hj)
  obtain rfl : c = cz := Option.some.inj (h.symm.trans e)
  rcases hc with rfl | ⟨c₀, k1, k2, -⟩
  · rfl
  · exact k2.trans k1

theorem HeldInv.proof_acquire {p p₀ p₁ : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml} {O : Finset ℕ}
    (hI : HeldInv lvl p O) (hj : Join p₀ (cell W ℓ cl) p)
    (hj₁ : Join p₀ (cell W ℓ (cl.setHeld true)) p₁) (hb : ∀ n' ∈ O, lvl cl.fml < n') :
    HeldInv lvl p₁ (insert (lvl cl.fml) O) := by
  have key : ∀ ℓ' c, p₁.2.2.1.val ℓ' = some c → c.held = true →
      (ℓ' = ℓ ∧ c.fml = cl.fml) ∨ (lvl c.fml ∈ O ∧ p.2.2.1.val ℓ' = some c) := by
    intro ℓ' c h hh
    by_cases hl : ℓ' = ℓ
    · rw [hl] at h
      exact Or.inl ⟨hl, (proof_join_cell_fml hj₁ h : c.fml = (cl.setHeld true).fml)⟩
    · have e : p.2.2.1.val ℓ' = some c := by
        rw [proof_join_cell_val_of_ne hj hl, ← proof_join_cell_val_of_ne hj₁ hl]
        exact h
      exact Or.inr ⟨hI.1 ℓ' c e hh, e⟩
  refine ⟨fun ℓ' c h hh => ?_, fun ℓ₁ ℓ₂ c₁ c₂ h₁ h₂ hh₁ hh₂ e => ?_⟩
  · rcases key ℓ' c h hh with ⟨-, e⟩ | ⟨hm, -⟩
    · rw [e]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hm
  · rcases key ℓ₁ c₁ h₁ hh₁ with ⟨r₁, e₁⟩ | ⟨m₁, k₁⟩ <;>
      rcases key ℓ₂ c₂ h₂ hh₂ with ⟨r₂, e₂⟩ | ⟨m₂, k₂⟩
    · exact r₁.trans r₂.symm
    · have hlt := hb _ m₂
      rw [← e, e₁] at hlt
      exact (lt_irrefl _ hlt).elim
    · have hlt := hb _ m₁
      rw [e, e₂] at hlt
      exact (lt_irrefl _ hlt).elim
    · exact hI.2 ℓ₁ ℓ₂ c₁ c₂ k₁ k₂ hh₁ hh₂ e

theorem HeldInv.proof_release {p p₀ p₁ p' : Part 𝔸 W Fml} {ℓ : 𝔸} {cl : LCell Fml} {O : Finset ℕ}
    (hI : HeldInv lvl p O) (hj : Join p₀ (cell W ℓ cl) p) (hh : cl.held = true)
    (hs : Sub p₁ p₀) (hj' : Join p₁ (cell W ℓ (cl.setHeld false)) p') :
    HeldInv lvl p' (O.erase (lvl cl.fml)) := by
  have hc : (cell W ℓ cl).2.2.1.val ℓ = some cl := FMap.val_single_self ℓ cl
  -- the cell of `ℓ` in `p` is held, with the formula of `cl`
  obtain ⟨cz, hz, hzh, hzf⟩ := HeldLe.proof_of_join_right hj ℓ cl hc hh
  -- so `p₀` has no held cell at `ℓ`
  have h0 : ∀ c, p₀.2.2.1.val ℓ = some c → c.held = false := by
    intro c h
    obtain ⟨_, hcj, -⟩ := FMap.join_val_some (part_join_iff.1 hj).2.2.1 h hc
    obtain ⟨-, -, -, k4, -⟩ := LCell.cjoin_iff.1 hcj
    cases hch : c.held
    · rfl
    · exact (k4 ⟨hch, hh⟩).elim
  have hle₀ : HeldLe p' p₀ :=
    (proof_heldLe_of_join_noHeld hj' (proof_noHeld_cell_iff.2 rfl)).proof_trans (HeldLe.proof_of_sub hs)
  have hle : HeldLe p' p := hle₀.proof_trans (HeldLe.proof_of_join_left hj)
  have hI' : HeldInv lvl p' O := hI.proof_of_le hle
  refine ⟨fun ℓ' c h hc' => Finset.mem_erase.2 ⟨fun e => ?_, hI'.1 ℓ' c h hc'⟩, hI'.2⟩
  obtain ⟨c₀, k₀, kh₀, -⟩ := hle₀ ℓ' c h hc'
  obtain ⟨d, kd, kdh, kde⟩ := hle ℓ' c h hc'
  have hl : ℓ' = ℓ := hI.2 ℓ' ℓ d cz kd hz kdh hzh (by rw [kde, hzf]; exact e)
  rw [hl] at k₀
  rw [h0 c₀ k₀] at kh₀
  exact Bool.false_ne_true kh₀

end Join

end SSA
