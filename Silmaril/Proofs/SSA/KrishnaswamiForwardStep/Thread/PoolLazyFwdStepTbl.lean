module

public import Silmaril.SSA.KrishnaswamiForwardStep.Thread.PoolLazyFwdStepTbl.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLazyFwdStepTbl.lean
   Revision 15c66f83a0031b17f41e3aecef9629df9981d07f. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V15c66f83.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt stripTok markHeld stripTok_empty markHeld_empty)
open _root_.SSA.Ve4af7af9.SC.Pool (slotTblEnv TakesOut)
open scoped Pointwise ProdAlg
open _root_.SSA.Ve2a996fe.SC.Pool

theorem proof_mem_tblEnv_lock {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {σ : Cfg 𝔸 S W Fml X} {ℓ : 𝔸} :
    Slot.lock ℓ ∈ σ.slots.filter (fun i => slotTblEnv i) ↔ ∃ e, σ.lk.val ℓ = some e := by
  rw [Finset.mem_filter, Cfg.lock_mem_slots, FMap.mem_dom_iff]
  simp [slotTblEnv]

theorem proof_mem_tblEnv_ent {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {σ : Cfg 𝔸 S W Fml X} {a : 𝔸} :
    Slot.ent a ∈ σ.slots.filter (fun i => slotTblEnv i) ↔ ∃ e, σ.th.val a = some e := by
  rw [Finset.mem_filter, Cfg.ent_mem_slots, FMap.mem_dom_iff]
  simp [slotTblEnv]

theorem proof_not_mem_tblEnv {𝔸 : Type u} [DecidableEq 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
    {σ : Cfg 𝔸 S W Fml X} {i : Slot 𝔸} (hi : slotTblEnv i = false) :
    i ∉ σ.slots.filter (fun i => slotTblEnv i) := fun h => by
  rw [(Finset.mem_filter.1 h).2] at hi; cases hi

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X X' : Type u}

theorem proof_heapRel_tbl {σa σa' : Cfg 𝔸 S W Fml X} {σb σb' : Cfg 𝔸 S W Fml X'}
    {ga gb : Part 𝔸 W Fml} (Lm Ta : Finset 𝔸)
    (hla : ∀ ℓ ∉ Lm, σa'.lk.val ℓ = σa.lk.val ℓ) (hlb : ∀ ℓ ∉ Lm, σb'.lk.val ℓ = σb.lk.val ℓ)
    (hta : ∀ a ∉ Ta, σa'.th.val a = σa.th.val a) (htb : ∀ a ∉ Ta, σb'.th.val a = σb.th.val a)
    (hl' : ∀ ℓ ∈ Lm, σa'.lk.val ℓ = σb'.lk.val ℓ) (hl : ∀ ℓ ∈ Lm, σa.lk.val ℓ = σb.lk.val ℓ)
    (ht' : ∀ a ∈ Ta, σa'.th.val a = σb'.th.val a) (ht : ∀ a ∈ Ta, σa.th.val a = σb.th.val a)
    (h : HeapRel σa ga σb gb) : HeapRel σa' ga σb' gb := by
  refine heapRel_change (Lm.image Slot.lock ∪ Ta.image Slot.ent) ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro i hi
    cases i with
    | lock ℓ =>
      have : ℓ ∉ Lm := fun h => hi (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      rw [proof_mem_tblEnv_lock, proof_mem_tblEnv_lock, hla ℓ this]
    | ent a =>
      have : a ∉ Ta := fun h => hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      rw [proof_mem_tblEnv_ent, proof_mem_tblEnv_ent, hta a this]
    | env => exact Iff.rfl.trans (by simp [Finset.mem_filter, slotTblEnv, Cfg.slots])
    | thr _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | tok _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | out _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | rest => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
  · intro i hi
    cases i with
    | lock ℓ =>
      have : ℓ ∉ Lm := fun h => hi (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      rw [proof_mem_tblEnv_lock, proof_mem_tblEnv_lock, hlb ℓ this]
    | ent a =>
      have : a ∉ Ta := fun h => hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      rw [proof_mem_tblEnv_ent, proof_mem_tblEnv_ent, htb a this]
    | env => exact Iff.rfl.trans (by simp [Finset.mem_filter, slotTblEnv, Cfg.slots])
    | thr _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | tok _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | out _ => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
    | rest => exact iff_of_false (proof_not_mem_tblEnv rfl) (proof_not_mem_tblEnv rfl)
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hi
      rw [proof_mem_tblEnv_lock, proof_mem_tblEnv_lock, hl' ℓ hℓ]
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      rw [proof_mem_tblEnv_ent, proof_mem_tblEnv_ent, ht' a ha]
  · intro i hi _
    cases i with
    | lock ℓ =>
      have : ℓ ∉ Lm := fun h => hi (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      simp only [Cfg.part, hla ℓ this]
    | ent a =>
      have : a ∉ Ta := fun h => hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      simp only [Cfg.part, hta a this]
    | env => rfl
    | _ => simp [slotTblEnv] at *
  · intro i hi _
    cases i with
    | lock ℓ =>
      have : ℓ ∉ Lm := fun h => hi (Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
      simp only [Cfg.part, hlb ℓ this]
    | ent a =>
      have : a ∉ Ta := fun h => hi (Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      simp only [Cfg.part, htb a this]
    | env => rfl
    | _ => simp [slotTblEnv] at *
  · intro i hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hi
      simp only [Cfg.part, hl' ℓ hℓ, hl ℓ hℓ]
      exact ⟨trivial, trivial⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hi
      simp only [Cfg.part, ht' a ha, ht a ha]
      exact ⟨trivial, trivial⟩

end

theorem proof_backTbl_sel_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) {m : 𝔸} {R : Fml} (hm : m ∉ x.priv)
    (hτ : τ.lk.val m = some (R, .held)) : SelLk ρ Pc x m := by
  have e := h.lk m
  rw [hτ] at e
  refine ⟨fun e₀ hx hc => ?_, fun hx hc => ?_⟩
  · simp only [hx, ite_eq_left hc] at e
    obtain rfl := (Option.some.inj e).symm
    rcases hc with hc | hc
    · exact hm hc
    · simp [LockE.isHeld] at hc
  · simp only [hx, ite_eq_left hc] at e
    cases e

theorem proof_backTbl_lk {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸} {Pc : Finset 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ τ' : Cfg 𝔸 S W Fml Y}
    (h : BackTbl ρ Pc σ x τ) (m : 𝔸) (hsel : SelLk ρ Pc x m)
    (hl : ∀ ℓ, ℓ ≠ m → σ'.lk.val ℓ = σ.lk.val ℓ) (hl' : ∀ ℓ, ℓ ≠ m → τ'.lk.val ℓ = τ.lk.val ℓ)
    (hm : τ'.lk.val m = σ'.lk.val m) (hth : σ'.th = σ.th) (hth' : τ'.th = τ.th) :
    BackTbl ρ Pc σ' x τ' := by
  refine ⟨fun ℓ => ?_, fun a => ?_⟩
  · by_cases hℓ : ℓ = m
    · subst hℓ
      rw [hm]
      cases hx : (ρ • x.pool).lk.val ℓ with
      | none => simp only [ite_eq_right (hsel.2 hx)]
      | some e₀ => simp only [ite_eq_right (hsel.1 e₀ hx)]
    · rw [hl' ℓ hℓ, h.lk ℓ, hl ℓ hℓ]
  · rw [hth', h.th a, hth]

theorem BackPool.proof_of_th {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y : Type u} {Z : Type u}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
    {Q : Type u} [MulAction (FinPerm 𝔸) Q] {ρ : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml Z} {x : LzSt 𝔸 S W Fml Y Q} {τ : Cfg 𝔸 S W Fml Y}
    (h : BackPool ρ σ x τ) (hth : σ'.th = σ.th) : BackPool ρ σ' x τ :=
  ⟨h.pool, h.tok, h.out, by rw [hth]; exact h.rest⟩

theorem proof_lk_of_part_cell {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)]
    {σ : Cfg 𝔸 S W Fml X} {sem : Fml → Set (Part 𝔸 W Fml)}
    {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {q : Part 𝔸 W Fml} (hs : σ.pool.val s = some (c, q))
    {n : 𝔸} {cc : LCell Fml} (hq : q.2.2.1.val n = some cc) :
    ∃ e : LockE (Part 𝔸 W Fml), σ.lk.val n = some (cc.fml, e) ∧
      (cc.held = true → e.isHeld = true) := by
  have hsub : Sub (σ.part g (.thr s)) z :=
    sub_of_slot hF.prod (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hs))
  rw [Cfg.part_thr_of hs] at hsub
  obtain ⟨r, hr⟩ := hsub
  have hj := cells_at (join_comm hr) n
  rw [hq] at hj
  have hz : ∃ c', z.2.2.1.val n = some c' ∧ c'.fml = cc.fml ∧ (cc.held = true → c'.held = true) := by
    cases hrn : r.2.2.1.val n with
    | none =>
      rw [hrn] at hj
      exact ⟨cc, OJoin.none_right_iff.1 hj, rfl, id⟩
    | some b =>
      rw [hrn] at hj
      obtain ⟨c', hc, e⟩ := OJoin.some_some_iff.1 hj
      obtain ⟨-, h2, -, -, h5⟩ := LCell.cjoin_iff.1 hc
      exact ⟨c', e, h2, fun h => by rw [h5, h, Bool.true_or]⟩
  obtain ⟨c', hz, hf, hh⟩ := hz
  have ha := hF.agree.cells n
  rw [hz] at ha
  cases hl : σ.lk.val n with
  | none => rw [hl] at ha; cases ha
  | some e =>
    rw [hl] at ha
    obtain rfl := Option.some.inj ha
    refine ⟨e.2, ?_, fun h => by simpa using hh h⟩
    simp only [LCell.full_fml] at hf
    rw [← hf]

end SSA.V15c66f83.SC.Pool
