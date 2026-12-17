module

public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEFit.Defs
public import Silmaril.SSA.KrishnaswamiPEProved.Thread.PoolSidesPEInv.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolSidesPEFit.lean
   Revision 2d0080c609ab86c94ceec0991a2a93b69b488fdf. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V2d0080c6.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.Vc314fd3e.SC.Pool
open _root_.SSA.Veacde6ef.SC.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {own : W → Finset 𝔸}

namespace PEFit

section Swap

variable {u u' : 𝔸} {P : Finset 𝔸}

omit [Infinite 𝔸] in
theorem proof_swap_fix {x : 𝔸} (h1 : x ≠ u) (h2 : x ≠ u') : FinPerm.swap u u' x = x :=
  FinPerm.swap_apply_of_ne_of_ne h1 h2

omit [Infinite 𝔸] in
theorem proof_swap_inv_apply (x : 𝔸) : (FinPerm.swap u u')⁻¹ x = FinPerm.swap u u' x := by
  rw [FinPerm.swap_inv]

omit [Infinite 𝔸] in
theorem proof_fix_of_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : x ∈ P) : FinPerm.swap u u' x = x :=
  proof_swap_fix (fun e => uP (e ▸ hx)) (fun e => u'P (e ▸ hx))

omit [Infinite 𝔸] in
theorem proof_mem_of_apply_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : FinPerm.swap u u' x ∈ P) :
    x ∈ P := by
  have := proof_fix_of_mem uP u'P hx
  rw [← FinPerm.inv_apply_self (FinPerm.swap u u') x, proof_swap_inv_apply, this]
  exact hx

omit [Infinite 𝔸] in
theorem proof_inv_not_mem (uP : u ∉ P) (u'P : u' ∉ P) {x : 𝔸} (hx : x ∉ P) :
    (FinPerm.swap u u')⁻¹ x ∉ P := by
  intro h
  rw [proof_swap_inv_apply] at h
  exact hx (proof_mem_of_apply_mem uP u'P h)

end Swap

theorem proof_join_mix {β : Type u} [NomCell 𝔸 β] {u u' : 𝔸} {P : Finset 𝔸}
    {m₁ m₂ m : FMap 𝔸 β} (uP : u ∉ P) (u'P : u' ∉ P) (hj : Join m₁ m₂ m)
    (h1 : ∀ a b, m₁.val a = some b → a ∉ P → FinPerm.swap u u' • b = b)
    (h2 : ∀ a b, m₂.val a = some b → a ∈ P → FinPerm.swap u u' • b = b)
    (hu : m₁.val u = none) (hu' : m₁.val u' = none) :
    Join m₁ (FinPerm.swap u u' • m₂) (mixMap P (FinPerm.swap u u') m) := by
  rw [FMap.join_iff]
  intro a
  rw [mixMap_val, FMap.smul_val]
  by_cases ha : a ∈ P
  · rw [ite_eq_left ha, proof_swap_inv_apply, proof_fix_of_mem uP u'P ha]
    have e : (m₂.val a).map (fun b => FinPerm.swap u u' • b) = m₂.val a := by
      cases e2 : m₂.val a with
      | none => rfl
      | some b => exact congrArg some (h2 a b e2 ha)
    rw [e]
    exact FMap.join_iff.1 hj a
  · rw [ite_eq_right ha, ite_eq_right (proof_inv_not_mem uP u'P ha), FMap.smul_val, proof_swap_inv_apply]
    by_cases hau : a = u
    · subst hau
      rw [FinPerm.swap_apply_left, hu, FMap.join_val_left_none hj hu']
      exact OJoin.none_left _
    by_cases hau' : a = u'
    · subst hau'
      rw [FinPerm.swap_apply_right, hu', FMap.join_val_left_none hj hu]
      exact OJoin.none_left _
    rw [proof_swap_fix hau hau']
    have := OJoin.map (f := fun b => FinPerm.swap u u' • b)
      (fun hc => NomCell.cjoin_smul _ hc) (FMap.join_iff.1 hj a)
    have e : (m₁.val a).map (fun b => FinPerm.swap u u' • b) = m₁.val a := by
      cases e1 : m₁.val a with
      | none => rfl
      | some b => exact congrArg some (h1 a b e1 ha)
    rwa [e] at this

theorem proof_mem_mixMap_dom
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type u} [SMul (FinPerm 𝔸) β] {u u' : 𝔸} {P : Finset 𝔸}
    {m : FMap 𝔸 β} (uP : u ∉ P) (u'P : u' ∉ P) {a : 𝔸} :
    a ∈ (mixMap P (FinPerm.swap u u') m).dom ↔
      (a ∈ P ∧ a ∈ m.dom) ∨ ((FinPerm.swap u u')⁻¹ a ∉ P ∧ (FinPerm.swap u u')⁻¹ a ∈ m.dom) := by
  rw [FMap.hdom, mixMap_val, FMap.smul_val, m.hdom, m.hdom]
  by_cases ha : a ∈ P
  · have hi : (FinPerm.swap u u')⁻¹ a = a := by rw [proof_swap_inv_apply, proof_fix_of_mem uP u'P ha]
    rw [ite_eq_left ha, hi]
    exact ⟨fun h => Or.inl ⟨ha, h⟩, fun h => h.elim (fun h' => h'.2) fun h' => absurd ha h'.1⟩
  · by_cases hb : (FinPerm.swap u u')⁻¹ a ∈ P
    · rw [ite_eq_right ha, ite_eq_left hb]
      exact ⟨fun h => absurd rfl h,
        fun h => h.elim (fun h' => absurd h'.1 ha) fun h' => absurd hb h'.1⟩
    · rw [ite_eq_right ha, ite_eq_right hb, ne_eq, Option.map_eq_none_iff]
      exact ⟨fun h => Or.inr ⟨hb, h⟩, fun h => h.elim (fun h' => absurd h'.1 ha) fun h' => h'.2⟩

theorem proof_bigJoin_pred {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι] {f : ι → L}
    {s : Finset ι} {x : L} (Q : L → Prop) (h0 : Q emp)
    (hj : ∀ a b c, Q a → Q b → Join a b c → Q c) (h : BigJoin f s x) (hs : ∀ i ∈ s, Q (f i)) :
    Q x := by
  induction h with
  | empty => exact h0
  | @insert i s r x _ _ hjx ih =>
    exact hj _ _ _ (hs i (Finset.mem_insert_self i s))
      (ih fun j hj' => hs j (Finset.mem_insert_of_mem hj')) hjx

theorem proof_supp_part_sub {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml}
    (h : Supports (↑D : Set 𝔸) σ) (hg : supp (𝔸 := 𝔸) g ⊆ D) (s : Slot 𝔸) :
    supp (𝔸 := 𝔸) (σ.part g s) ⊆ D := by
  have he : supp (𝔸 := 𝔸) (emp : Part 𝔸 W Fml) ⊆ D := by
    rw [supp_emp]; exact Finset.empty_subset _
  cases s with
  | thr t =>
    cases e : σ.pool.val t with
    | none => rw [show σ.part g (.thr t) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_thr_of e]; exact (Cfg.supports_thr h e).2.2
  | tok t => exact Cfg.supp_tokPart h
  | lock ℓ =>
    cases e : σ.lk.val ℓ with
    | none => rw [show σ.part g (.lock ℓ) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_lock_of e]; exact supp_lk_part h e
  | ent a =>
    cases e : σ.th.val a with
    | none => rw [show σ.part g (.ent a) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_ent_of e]; exact supp_th_part h e
  | out t =>
    cases e : σ.out.val t with
    | none => rw [show σ.part g (.out t) = emp by simp [Cfg.part, e]]; exact he
    | some c => rw [Cfg.part_out_of e]; exact (Cfg.supports_out h e).2.2
  | rest => exact Cfg.supp_rest h
  | env => exact hg

section Mix

variable {π : FinPerm 𝔸} {PL PT : Finset 𝔸}

theorem proof_agree_mix
    {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
    [Nominal 𝔸 Fml] {π : FinPerm 𝔸} {PL : Finset 𝔸} {PT : Finset 𝔸}
    {T : Tbl 𝔸 W Fml} {z : Part 𝔸 W Fml} (w : W) (h : T.Agree z) :
    (mixTbl π PL PT T).Agree
      ((w, mixMap PT π z.2.1, mixMap PL π z.2.2.1, mixMap PT π z.2.2.2) : Part 𝔸 W Fml) := by
  refine ⟨fun a => ?_, fun ℓ => ?_, fun a Q hQ => ?_, fun a Q p hQ => ?_⟩
  · show (mixMap PT π z.2.1).val a = ((mixMap PT π T.th).val a).map _
    rw [mixMap_val, mixMap_val]
    split_ifs
    · exact h.hdls a
    · rfl
    · rw [FMap.smul_val, FMap.smul_val, h.hdls]
      cases T.th.val (π⁻¹ a) <;> rfl
  · show (mixMap PL π z.2.2.1).val ℓ = ((mixMap PL π T.lk).val ℓ).map _
    rw [mixMap_val, mixMap_val]
    split_ifs
    · exact h.cells ℓ
    · rfl
    · rw [FMap.smul_val, FMap.smul_val, h.cells]
      cases T.lk.val (π⁻¹ ℓ) with
      | none => rfl
      | some e =>
        obtain ⟨R, le⟩ := e
        cases le <;> rfl
  · change (mixMap PT π T.th).val a = _ at hQ
    show (mixMap PT π z.2.2.2).val a = _
    rw [mixMap_val] at hQ ⊢
    split_ifs at hQ ⊢
    · exact h.runs a Q hQ
    · rw [FMap.smul_val] at hQ ⊢
      obtain ⟨⟨Q₀, te⟩, he, hEq⟩ := Option.map_eq_some_iff.1 hQ
      cases te with
      | running =>
        have hq : π • Q₀ = Q := congrArg Prod.fst hEq
        rw [h.runs _ Q₀ he, ← hq]
        rfl
      | stopped p₀ => cases congrArg Prod.snd hEq
  · change (mixMap PT π T.th).val a = _ at hQ
    show (mixMap PT π z.2.2.2).val a = _
    rw [mixMap_val] at hQ ⊢
    split_ifs at hQ ⊢
    · exact h.stopped a Q p hQ
    · rw [FMap.smul_val] at hQ ⊢
      obtain ⟨⟨Q₀, te⟩, he, hEq⟩ := Option.map_eq_some_iff.1 hQ
      cases te with
      | running => cases congrArg Prod.snd hEq
      | stopped p₀ => rw [h.stopped _ Q₀ p₀ he]; rfl

theorem proof_good_mix
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {T : Tbl 𝔸 W Fml} (h : T.Good sem) : (mixTbl π PL PT T).Good sem := by
  refine ⟨fun ℓ R r hR => ?_, fun a Q p hQ => ?_, fun ℓ e he => ?_⟩
  · change (mixMap PL π T.lk).val ℓ = _ at hR
    rw [mixMap_val] at hR
    split_ifs at hR
    · exact h.free ℓ R r hR
    · rw [FMap.smul_val] at hR
      obtain ⟨⟨R₀, le⟩, he, hEq⟩ := Option.map_eq_some_iff.1 hR
      cases le with
      | free r₀ =>
        have h1 : π • R₀ = R := congrArg Prod.fst hEq
        have h2 : (LockE.free (π • r₀) : LockE (Part 𝔸 W Fml)) = LockE.free r :=
          congrArg Prod.snd hEq
        cases h2
        rw [← h1]
        exact hsem π R₀ r₀ (h.free _ R₀ r₀ he)
      | held => cases congrArg Prod.snd hEq
  · change (mixMap PT π T.th).val a = _ at hQ
    rw [mixMap_val] at hQ
    split_ifs at hQ
    · exact h.stopped a Q p hQ
    · rw [FMap.smul_val] at hQ
      obtain ⟨⟨Q₀, te⟩, he, hEq⟩ := Option.map_eq_some_iff.1 hQ
      cases te with
      | stopped p₀ =>
        have h1 : π • Q₀ = Q := congrArg Prod.fst hEq
        have h2 : (ThrE.stopped (π • p₀) : ThrE (Part 𝔸 W Fml)) = ThrE.stopped p :=
          congrArg Prod.snd hEq
        cases h2
        rw [← h1]
        exact hsem π Q₀ p₀ (h.stopped _ Q₀ p₀ he)
      | running => cases congrArg Prod.snd hEq
  · change (mixMap PL π T.lk).val ℓ = _ at he
    rw [mixMap_val] at he
    split_ifs at he
    · exact h.precise ℓ e he
    · rw [FMap.smul_val] at he
      obtain ⟨e₀, he₀, rfl⟩ := Option.map_eq_some_iff.1 he
      exact Precise.smul hsem π (h.precise _ e₀ he₀)

end Mix

end PEFit

end SSA.V2d0080c6.SC.Pool
