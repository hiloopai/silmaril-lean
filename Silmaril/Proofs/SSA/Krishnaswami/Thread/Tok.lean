module

public import Silmaril.SSA.Krishnaswami.Thread.Tok.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/Tok.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

namespace LCell

variable {𝔸 : Type*} {Fml : Type*}

theorem proof_not_cjoin_full {a c : LCell Fml} {s : Bool} {R : Fml} : ¬ Cell.cjoin a (full s R) c := by
  rintro ⟨-, -, h3, -, -⟩
  have := a.pos
  have := c.le
  rw [full_q] at h3
  linarith

section Nominal

variable [SMul (FinPerm 𝔸) Fml]

@[local simp] theorem proof_smul_q (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).q = c.q := rfl

@[local simp] theorem proof_smul_held (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).held = c.held := rfl

@[local simp] theorem proof_smul_fml (π : FinPerm 𝔸) (c : LCell Fml) : (π • c).fml = π • c.fml := rfl

end Nominal

end LCell

open scoped ProdAlg

section Parts

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml]

theorem Sub.proof_trans {L : Type*} [SepAlg L] {p q z : L} (h1 : Sub p q) (h2 : Sub q z) : Sub p z := by
  obtain ⟨r, hr⟩ := h1
  obtain ⟨r', hr'⟩ := h2
  obtain ⟨x, hx, hx'⟩ := join_assoc (join_comm hr) (join_comm hr')
  exact ⟨x, join_comm hx'⟩

theorem proof_hdl_sub {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (h : Sub (hdl W a Q) z) :
    z.2.1.val a = some ⟨Q⟩ := by
  obtain ⟨r, -, hr, -, -⟩ := h
  have h1 := hr a
  rw [show (hdl W a Q).2.1.val a = some ⟨Q⟩ from FMap.val_single_self a _] at h1
  cases hra : r.2.1.val a with
  | none => rw [hra] at h1; exact h1
  | some x =>
    rw [hra] at h1
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
    exact (Excl.not_cjoin hc).elim

theorem proof_cell_sub {ℓ : 𝔸} {c : LCell Fml} {z : Part 𝔸 W Fml} (h : Sub (cell W ℓ c) z) :
    ∃ cz, z.2.2.1.val ℓ = some cz ∧ (cz = c ∨ ∃ c₀, Cell.cjoin c₀ c cz) := by
  obtain ⟨r, -, -, hr, -⟩ := h
  have h1 := hr ℓ
  rw [show (cell W ℓ c).2.2.1.val ℓ = some c from FMap.val_single_self ℓ _] at h1
  cases hrl : r.2.2.1.val ℓ with
  | none => rw [hrl] at h1; exact ⟨c, h1, Or.inl rfl⟩
  | some c₀ =>
    rw [hrl] at h1
    obtain ⟨cz, hc, e⟩ := OJoin.some_some_iff.1 h1
    exact ⟨cz, e, Or.inr ⟨c₀, hc⟩⟩

theorem proof_cell_sub_full {ℓ : 𝔸} {c : LCell Fml} {z : Part 𝔸 W Fml} {s : Bool} {R : Fml}
    (h : Sub (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some (LCell.full s R)) :
    c.fml = R ∧ (c.held = true → s = true) := by
  obtain ⟨cz, e, hc⟩ := proof_cell_sub h
  obtain rfl : LCell.full s R = cz := Option.some.inj (hz.symm.trans e)
  rcases hc with rfl | ⟨c₀, h1, h2, -, -, h5⟩
  · exact ⟨rfl, id⟩
  · refine ⟨(h1.symm.trans h2.symm).trans rfl, fun hh => ?_⟩
    rw [LCell.full_held, hh, Bool.or_true] at h5
    exact h5

theorem proof_cell_full_sub {ℓ : 𝔸} {s : Bool} {R : Fml} {z : Part 𝔸 W Fml}
    (h : Sub (cell W ℓ (LCell.full s R)) z) : z.2.2.1.val ℓ = some (LCell.full s R) := by
  obtain ⟨cz, e, hc⟩ := proof_cell_sub h
  rcases hc with rfl | ⟨c₀, hc⟩
  · exact e
  · exact (LCell.proof_not_cjoin_full hc).elim

theorem proof_runTok_sub {a : 𝔸} {Q : Fml} {z : Part 𝔸 W Fml} (h : Sub (runTok W a Q) z) :
    z.2.2.2.val a = some ⟨Q⟩ := by
  obtain ⟨r, -, -, -, hr⟩ := h
  have h1 := hr a
  rw [show (runTok W a Q).2.2.2.val a = some ⟨Q⟩ from FMap.val_single_self a _] at h1
  cases hra : r.2.2.2.val a with
  | none => rw [hra] at h1; exact h1
  | some x =>
    rw [hra] at h1
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 h1
    exact (Excl.not_cjoin hc).elim

theorem proof_not_mem_of_join_runTok {a : 𝔸} {Q : Fml} {p z : Part 𝔸 W Fml}
    (h : Join p (runTok W a Q) z) : p.2.2.2.val a = none := by
  have h1 := h.2.2.2 a
  rw [show (runTok W a Q).2.2.2.val a = some ⟨Q⟩ from FMap.val_single_self a _] at h1
  cases hpa : p.2.2.2.val a with
  | none => rfl
  | some x =>
    rw [hpa] at h1
    cases hz : z.2.2.2.val a with
    | none => rw [hz] at h1; exact h1.elim
    | some y =>
      rw [hz] at h1
      exact (Excl.not_cjoin h1).elim

theorem proof_cell_flip {ℓ : 𝔸} {c : LCell Fml} {e z : Part 𝔸 W Fml} {s : Bool} {R : Fml}
    (hj : Join e (cell W ℓ c) z) (hz : z.2.2.1.val ℓ = some (LCell.full s R))
    (hs : c.held = true ∨ s = false) (b : Bool) :
    Join e (cell W ℓ (c.setHeld b)) (z.1, z.2.1, z.2.2.1.insert ℓ (LCell.full b R), z.2.2.2) := by
  obtain ⟨h1, h2, h3, h5⟩ := hj
  refine ⟨h1, h2, fun x => ?_, h5⟩
  by_cases hx : x = ℓ
  · subst hx
    have h4 := h3 x
    rw [show (cell W x c).2.2.1.val x = some c from FMap.val_single_self x _, hz] at h4
    rw [show (cell W x (c.setHeld b)).2.2.1.val x = some (c.setHeld b) from FMap.val_single_self x _,
      FMap.val_insert_self]
    cases hex : e.2.2.1.val x with
    | none =>
      rw [hex] at h4
      obtain rfl : LCell.full s R = c := Option.some.inj h4
      exact rfl
    | some c₀ =>
      rw [hex] at h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := OJoin.some_iff.1 h4
      have hc₀ : c₀.held = false := by
        cases h : c₀.held
        · rfl
        · rcases hs with hc | rfl
          · exact (k4 ⟨h, hc⟩).elim
          · rw [LCell.full_held, h, Bool.true_or] at k5
            exact (Bool.false_ne_true k5).elim
      refine OJoin.some_iff.2 ⟨k1, k2, k3, fun h => ?_, ?_⟩
      · rw [hc₀] at h
        exact Bool.false_ne_true h.1
      · rw [hc₀, Bool.false_or]
        rfl
  · have h4 := h3 x
    rw [show (cell W ℓ c).2.2.1.val x = none from FMap.val_single_of_ne hx _] at h4
    rw [show (cell W ℓ (c.setHeld b)).2.2.1.val x = none from FMap.val_single_of_ne hx _,
      FMap.val_insert_of_ne _ hx]
    exact h4

theorem proof_supp_hdl (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (hdl W a Q) = insert a (supp Q) := by
  unfold hdl
  rw [supp_prod, supp_prod, supp_prod, supp_emp, FMap.supp_empty, FMap.supp_empty,
    Finset.empty_union, Finset.union_empty, Finset.union_empty]
  ext x
  rw [FMap.mem_supp, Finset.mem_insert, FMap.dom_single, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨a', b, hb, hx⟩)
    · exact Or.inl h
    · by_cases ha : a' = a
      · subst ha
        rw [FMap.val_single_self] at hb
        obtain rfl := Option.some.inj hb
        rw [Excl.supp_mk] at hx
        exact Or.inr hx
      · rw [FMap.val_single_of_ne ha] at hb
        exact (Option.some_ne_none b hb.symm).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨a, ⟨Q⟩, FMap.val_single_self a _, by rw [Excl.supp_mk]; exact h⟩

theorem proof_supp_cell (ℓ : 𝔸) (c : LCell Fml) : supp (𝔸 := 𝔸) (cell W ℓ c) = insert ℓ (supp c.fml) := by
  unfold cell
  rw [supp_prod, supp_prod, supp_prod, supp_emp, FMap.supp_empty,
    Finset.empty_union, Finset.empty_union, Finset.union_empty]
  ext x
  rw [FMap.mem_supp, Finset.mem_insert, FMap.dom_single, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨a', b, hb, hx⟩)
    · exact Or.inl h
    · by_cases ha : a' = ℓ
      · subst ha
        rw [FMap.val_single_self] at hb
        obtain rfl := Option.some.inj hb
        rw [LCell.supp_eq] at hx
        exact Or.inr hx
      · rw [FMap.val_single_of_ne ha] at hb
        exact (Option.some_ne_none b hb.symm).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨ℓ, c, FMap.val_single_self ℓ _, by rw [LCell.supp_eq]; exact h⟩

theorem proof_supp_runTok (a : 𝔸) (Q : Fml) : supp (𝔸 := 𝔸) (runTok W a Q) = insert a (supp Q) := by
  unfold runTok
  rw [supp_prod, supp_prod, supp_prod, supp_emp, FMap.supp_empty, FMap.supp_empty,
    Finset.empty_union, Finset.empty_union, Finset.empty_union]
  ext x
  rw [FMap.mem_supp, Finset.mem_insert, FMap.dom_single, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨a', b, hb, hx⟩)
    · exact Or.inl h
    · by_cases ha : a' = a
      · subst ha
        rw [FMap.val_single_self] at hb
        obtain rfl := Option.some.inj hb
        rw [Excl.supp_mk] at hx
        exact Or.inr hx
      · rw [FMap.val_single_of_ne ha] at hb
        exact (Option.some_ne_none b hb.symm).elim
  · rintro (h | h)
    · exact Or.inl h
    · exact Or.inr ⟨a, ⟨Q⟩, FMap.val_single_self a _, by rw [Excl.supp_mk]; exact h⟩

end Parts

end SSA
