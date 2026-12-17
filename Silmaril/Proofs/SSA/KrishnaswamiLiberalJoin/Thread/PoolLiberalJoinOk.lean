module

public import Silmaril.SSA.KrishnaswamiLiberalJoin.Thread.PoolLiberalJoinOk.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLiberalJoinOk.lean
   Revision 6807f84994b3fcea242231f64cc8f6ebc6d1246e. See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V6807f849.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open _root_.SSA.SC.Pool (LibSt LbThr markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul)
open scoped Pointwise ProdAlg

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_libJoin_atBot {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoin M sem E G π v u m) (hb : v.2.1.AtBot) : u.2.1.AtBot := by
  obtain ⟨t, p, ht⟩ := hb
  have hm : m.pool.val t = some (⊥, p) := h.mg.pool.left ht
  rw [h.pool]
  exact ⟨π t, π • p, (FMap.smul_val_of_some π hm).trans
    (congrArg (fun c => some (c, π • p)) (Tree.smul_bot π))⟩

theorem proof_transfer_step (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {D U : Finset 𝔸} {m : Cfg 𝔸 S W Fml X} {q : E.Q} {π : FinPerm 𝔸}
    {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hGD : G ⊆ D) (hm : Supports (↑D : Set 𝔸) m)
    (hq : Supports (↑D : Set 𝔸) q) (hπ : ∀ a ∈ G, π a = a)
    (h : (sys M sem E).step (D, m, q) w) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q), (∀ a ∈ G, π' a = a) ∧
      (sys M sem E).step (U, π • m, π • q) u' ∧ u'.2.1 = π' • w.2.1 ∧ u'.2.2 = π' • w.2.2 := by
  have hK : Known E D m q := ⟨hN.mono hGD, hm, hq⟩
  cases h with
  | @mk _ _ σ' _ t B N z hF hs hd =>
    obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := U) hGD hK hπ hd
    have hF' := hF.smul hsem π'
    have hs' := hs.smul hE hsem π'
    rw [← hN.part π' hπ', eσ, eq] at hF' hs'
    refine ⟨π', _, hπ', EStep.mk (D := U) hF' hs' (hd'.mono_right ?_), rfl, eq.symm⟩
    exact Finset.union_subset_union_left Finset.subset_union_right

theorem proof_transfer_move
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {D U : Finset 𝔸} {m : Cfg 𝔸 S W Fml X} {q : E.Q} {π : FinPerm 𝔸}
    {acc : Bool} {w : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hGD : G ⊆ D)
    (hm : Supports (↑D : Set 𝔸) m) (hq : Supports (↑D : Set 𝔸) q) (hπ : ∀ a ∈ G, π a = a)
    (h : (sys M sem E).move (D, m, q) acc w) :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q), (∀ a ∈ G, π' a = a) ∧
      (sys M sem E).move (U, π • m, π • q) acc u' ∧ u'.2.1 = π' • w.2.1 ∧
        u'.2.2 = π' • w.2.2 := by
  have hK : Known E D m q := ⟨hN.mono hGD, hm, hq⟩
  cases h with
  | @mk _ _ σ' _ q' B N l z hF hm' hmv hfit hd =>
    obtain ⟨π', hπ', eσ, eq, -, hd'⟩ := exists_more (s := U) hGD hK hπ hd
    have hF' := hF.smul hsem π'
    have hm'' := hN.move π' hπ' q B N l acc q' hm'
    have hmv' := hmv.smul hsem π'
    have hfit' := hfit.smul hsem π'
    rw [← hN.part π' hπ' q, eσ, eq] at hF'
    rw [eq] at hm''
    rw [← hN.part π' hπ' q, ← hN.part π' hπ' q', eσ, eq] at hmv'
    rw [← hN.part π' hπ' q'] at hfit'
    refine ⟨π', _, hπ', EMove.mk (mv := fun q B N l q' => E.move q B N l acc q') (D := U) hF' hm''
      hmv' hfit' (hd'.mono_right ?_), rfl, rfl⟩
    exact Finset.union_subset_union_left Finset.subset_union_right

end

theorem Spl.proof_core_eq {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    {σ₂ : Cfg 𝔸 S W Fml X}
    (h : Spl σ σ₁ σ₂) : σ.core = σ₁.core ∪ σ₂.core := by
  ext i
  cases i with
  | thr a => simp [Cfg.mem_core_thr, h.pool.mem_dom]
  | tok a => simp [Cfg.mem_core_tok, h.tok.mem_dom]
  | lock ℓ => simp [Cfg.mem_core_lock, h.lk.mem_dom]
  | ent a => simp [Cfg.mem_core_ent, h.th.mem_dom]
  | out a => simp [Cfg.mem_core_out, h.out.mem_dom]
  | rest => simp [Cfg.rest_not_mem_core]
  | env => simp [Cfg.env_not_mem_core]

theorem Spl.proof_core_disj {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X} {σ₁ : Cfg 𝔸 S W Fml X}
    {σ₂ : Cfg 𝔸 S W Fml X}
    (h : Spl σ σ₁ σ₂) : Disjoint σ₁.core σ₂.core :=
  Finset.disjoint_left.2 fun i h₁ h₂ => by
    cases i with
    | thr a =>
      exact Finset.disjoint_left.1 h.pool.disjoint (Cfg.mem_core_thr.1 h₁) (Cfg.mem_core_thr.1 h₂)
    | tok a =>
      exact Finset.disjoint_left.1 h.tok.disjoint (Cfg.mem_core_tok.1 h₁) (Cfg.mem_core_tok.1 h₂)
    | lock ℓ =>
      exact Finset.disjoint_left.1 h.lk.disjoint (Cfg.mem_core_lock.1 h₁) (Cfg.mem_core_lock.1 h₂)
    | ent a =>
      exact Finset.disjoint_left.1 h.th.disjoint (Cfg.mem_core_ent.1 h₁) (Cfg.mem_core_ent.1 h₂)
    | out a =>
      exact Finset.disjoint_left.1 h.out.disjoint (Cfg.mem_core_out.1 h₁) (Cfg.mem_core_out.1 h₂)
    | rest => exact Cfg.rest_not_mem_core h₁
    | env => exact Cfg.env_not_mem_core h₁

theorem Spl.proof_part_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {σ : Cfg 𝔸 S W Fml X}
    {σ₀ : Cfg 𝔸 S W Fml X} (hpool : ∀ {a x}, σ₀.pool.val a = some x → σ.pool.val a = some x)
    (htok : ∀ {a x}, σ₀.tok.val a = some x → σ.tok.val a = some x)
    (hlk : ∀ {a x}, σ₀.lk.val a = some x → σ.lk.val a = some x)
    (hth : ∀ {a x}, σ₀.th.val a = some x → σ.th.val a = some x)
    (hout : ∀ {a x}, σ₀.out.val a = some x → σ.out.val a = some x)
    (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₀.core) : σ.part g i = σ₀.part g' i := by
  cases i with
  | thr a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.mem_core_thr.1 hi)
    rw [Cfg.part_thr_of hx, Cfg.part_thr_of (hpool hx)]
  | tok a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.mem_core_tok.1 hi)
    rw [Cfg.part_tok_of hx, Cfg.part_tok_of (htok hx)]
  | lock ℓ =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.mem_core_lock.1 hi)
    rw [Cfg.part_lock_of hx, Cfg.part_lock_of (hlk hx)]
  | ent a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.mem_core_ent.1 hi)
    rw [Cfg.part_ent_of hx, Cfg.part_ent_of (hth hx)]
  | out a =>
    obtain ⟨x, hx⟩ := FMap.mem_dom_iff.1 (Cfg.mem_core_out.1 hi)
    rw [Cfg.part_out_of hx, Cfg.part_out_of (hout hx)]
  | rest => exact absurd hi Cfg.rest_not_mem_core
  | env => exact absurd hi Cfg.env_not_mem_core

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

variable {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X}

theorem Spl.proof_part_left (h : Spl σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₁.core) :
    σ.part g i = σ₁.part g' i :=
  Spl.proof_part_of h.pool.left h.tok.left h.lk.left h.th.left h.out.left g g' hi

theorem Spl.proof_part_right (h : Spl σ σ₁ σ₂) (g g' : Part 𝔸 W Fml) {i : Slot 𝔸} (hi : i ∈ σ₂.core) :
    σ.part g i = σ₂.part g' i :=
  Spl.proof_part_of h.pool.right h.tok.right h.lk.right h.th.right h.out.right g g' hi

theorem Spl.proof_core_iff (h : Spl σ σ₁ σ₂) (g g₁ g₂ : Part 𝔸 W Fml) {x : Part 𝔸 W Fml} :
    BigJoin (σ.part g) σ.core x ↔
      ∃ x₁ x₂, BigJoin (σ₁.part g₁) σ₁.core x₁ ∧ BigJoin (σ₂.part g₂) σ₂.core x₂ ∧
        Join x₁ x₂ x := by
  rw [h.proof_core_eq]
  constructor
  · intro hx
    obtain ⟨x₁, x₂, h₁, h₂, hj⟩ := BigJoin.split h.proof_core_disj hx
    exact ⟨x₁, x₂, h₁.congr fun i hi => h.proof_part_left g g₁ hi,
      h₂.congr fun i hi => h.proof_part_right g g₂ hi, hj⟩
  · rintro ⟨x₁, x₂, h₁, h₂, hj⟩
    exact BigJoin.union h.proof_core_disj (h₁.congr fun i hi => (h.proof_part_left g g₁ hi).symm)
      (h₂.congr fun i hi => (h.proof_part_right g g₂ hi).symm) hj

theorem Spl.proof_prod_iff (h : Spl σ σ₁ σ₂) {g g₁ z : Part 𝔸 W Fml}
    (hs : BigJoin (σ₂.part g) σ₂.slots g₁) :
    BigJoin (σ.part g) σ.slots z ↔ BigJoin (σ₁.part g₁) σ₁.slots z := by
  obtain ⟨x₂, y₂, hx₂, hr₂, hg₂⟩ := Cfg.prod_iff.1 hs
  refine Cfg.prod_iff.trans (Iff.trans ?_ Cfg.prod_iff.symm)
  constructor
  · rintro ⟨x, y, hx, hrx, hgy⟩
    obtain ⟨x₁, x₂', h₁, h₂, hj⟩ := (h.proof_core_iff g g₁ g).1 hx
    obtain rfl := h₂.func hx₂
    obtain ⟨a, b, ha, hb, hab⟩ := join_inter h.rest hj hrx
    obtain rfl := join_func hb hr₂
    obtain ⟨gb, hgb, hz⟩ := join_assoc' hgy (join_comm hab)
    obtain rfl := join_func hgb hg₂
    exact ⟨x₁, a, h₁, ha, hz⟩
  · rintro ⟨x₁, a, h₁, ha, hz⟩
    obtain ⟨ba, hba, hgz⟩ := join_assoc hg₂ hz
    obtain ⟨r, x, hr, hx, hrx⟩ := join_inter hr₂ ha hba
    obtain rfl := join_func (join_comm hr) h.rest
    exact ⟨x, ba, (h.proof_core_iff g g₁ g).2 ⟨x₁, x₂, h₁, hx₂, join_comm hx⟩, hrx, hgz⟩

end

theorem LibMg.proof_spl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : LibMg ρ o m) (hold : o.pool.lk.dom ∪ o.pool.th.dom ⊆ o.priv ∧
      Disjoint o.priv (ρ.lk.dom ∪ ρ.th.dom)) : Spl m ρ o.pool := by
  have hρ : ∀ a ∈ o.priv, ρ.lk.val a = none ∧ ρ.th.val a = none := fun a ha =>
    ⟨FMap.not_mem_dom_iff.1 fun hm => Finset.disjoint_left.1 hold.2 ha (Finset.mem_union_left _ hm),
      FMap.not_mem_dom_iff.1 fun hm => Finset.disjoint_left.1 hold.2 ha (Finset.mem_union_right _ hm)⟩
  have ho : ∀ a, a ∉ o.priv → o.pool.lk.val a = none ∧ o.pool.th.val a = none := fun a ha =>
    ⟨FMap.not_mem_dom_iff.1 fun hm => ha (hold.1 (Finset.mem_union_left _ hm)),
      FMap.not_mem_dom_iff.1 fun hm => ha (hold.1 (Finset.mem_union_right _ hm))⟩
  refine ⟨fun a => ?_, fun a => ?_, h.pool, h.tok, h.out, h.rest⟩
  · by_cases ha : a ∈ o.priv
    · exact Or.inr ⟨by rw [h.lk, ite_eq_left ha], (hρ a ha).1⟩
    · exact Or.inl ⟨by rw [h.lk, ite_eq_right ha], (ho a ha).1⟩
  · by_cases ha : a ∈ o.priv
    · exact Or.inr ⟨by rw [h.th, ite_eq_left ha], (hρ a ha).2⟩
    · exact Or.inl ⟨by rw [h.th, ite_eq_right ha], (ho a ha).2⟩

theorem TblMg.proof_lk_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) : Tm.lk.val a = T.lk.val a := by
  rw [h.1, ite_eq_right ha]

theorem TblMg.proof_th_of {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) : Tm.th.val a = T.th.val a := by
  rw [h.2, ite_eq_right ha]

theorem TblMg.proof_thIns {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) (e : Fml × ThrE (Part 𝔸 W Fml)) :
    TblMg P T₂ (T.thIns a e) (Tm.thIns a e) := by
  refine ⟨h.1, fun b => ?_⟩
  show (Tm.th.insert a e).val b = if b ∈ P then T₂.th.val b else (T.th.insert a e).val b
  by_cases hb : b = a
  · subst hb
    rw [ite_eq_right ha, FMap.val_insert_self, FMap.val_insert_self]
  · rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb, h.2]

theorem TblMg.proof_thDel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) :
    TblMg P T₂ (T.thDel a) (Tm.thDel a) := by
  refine ⟨h.1, fun b => ?_⟩
  show (Tm.th.erase a).val b = if b ∈ P then T₂.th.val b else (T.th.erase a).val b
  by_cases hb : b = a
  · subst hb
    rw [ite_eq_right ha, FMap.val_erase_self, FMap.val_erase_self]
  · rw [FMap.val_erase_of_ne _ hb, FMap.val_erase_of_ne _ hb, h.2]

theorem TblMg.proof_lkIns {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) (e : Fml × LockE (Part 𝔸 W Fml)) :
    TblMg P T₂ (T.lkIns a e) (Tm.lkIns a e) := by
  refine ⟨fun b => ?_, h.2⟩
  show (Tm.lk.insert a e).val b = if b ∈ P then T₂.lk.val b else (T.lk.insert a e).val b
  by_cases hb : b = a
  · subst hb
    rw [ite_eq_right ha, FMap.val_insert_self, FMap.val_insert_self]
  · rw [FMap.val_insert_of_ne _ hb, FMap.val_insert_of_ne _ hb, h.1]

theorem TblMg.proof_lkDel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W : Type u} [NomSepAlg 𝔸 W]
    {Fml : Type u} [Nominal 𝔸 Fml] {P : Finset 𝔸} {T₂ : Tbl 𝔸 W Fml} {T : Tbl 𝔸 W Fml}
    {Tm : Tbl 𝔸 W Fml}
    (h : TblMg P T₂ T Tm) {a : 𝔸} (ha : a ∉ P) :
    TblMg P T₂ (T.lkDel a) (Tm.lkDel a) := by
  refine ⟨fun b => ?_, h.2⟩
  show (Tm.lk.erase a).val b = if b ∈ P then T₂.lk.val b else (T.lk.erase a).val b
  by_cases hb : b = a
  · subst hb
    rw [ite_eq_right ha, FMap.val_erase_self, FMap.val_erase_self]
  · rw [FMap.val_erase_of_ne _ hb, FMap.val_erase_of_ne _ hb, h.1]

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem TAct.proof_mg {P : Finset 𝔸} {T₂ T Tm T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml}
    {l : SSA.Pool.Lbl 𝔸 W Fml} (h : TAct sem T p l T' p') (hm : TblMg P T₂ T Tm)
    (hmade : ∀ n ∈ l.made, n ∉ P) (hP : Disjoint P (T.lk.dom ∪ T.th.dom)) :
    ∃ Tm', TAct sem Tm p l Tm' p' ∧ TblMg P T₂ T' Tm' := by
  have hth : ∀ {a x}, T.th.val a = some x → a ∉ P := fun hx hP' =>
    Finset.disjoint_left.1 hP hP' (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hx))
  have hlk : ∀ {a x}, T.lk.val a = some x → a ∉ P := fun hx hP' =>
    Finset.disjoint_left.1 hP hP' (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hx))
  cases h with
  | fork a Q ha hj =>
    have haP : a ∉ P := hmade a (Finset.mem_singleton_self a)
    exact ⟨_, .fork a Q (by rw [hm.proof_th_of haP]; exact ha) hj, hm.proof_thIns haP _⟩
  | stop a Q pq ha hpq hj =>
    exact ⟨_, .stop a Q pq (by rw [hm.proof_th_of (hth ha)]; exact ha) hpq hj, hm.proof_thIns (hth ha) _⟩
  | join a Q pq hj ha hj' =>
    exact ⟨_, .join a Q pq hj (by rw [hm.proof_th_of (hth ha)]; exact ha) hj', hm.proof_thDel (hth ha)⟩
  | detach a Q e hj hQ ha he =>
    exact ⟨_, .detach a Q e hj hQ (by rw [hm.proof_th_of (hth ha)]; exact ha) he, hm.proof_thDel (hth ha)⟩
  | newlock ℓ R pR hPr hl hpR hj hj' =>
    have hℓ : ℓ ∉ P := hmade ℓ (Finset.mem_singleton_self ℓ)
    exact ⟨_, .newlock ℓ R pR hPr (by rw [hm.proof_lk_of hℓ]; exact hl) hpR hj hj', hm.proof_lkIns hℓ _⟩
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    exact ⟨_, .acquire ℓ cl r hh hj (by rw [hm.proof_lk_of (hlk hl)]; exact hl) hj₁ hj',
      hm.proof_lkIns (hlk hl) _⟩
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    exact ⟨_, .release ℓ cl pR hh hj (by rw [hm.proof_lk_of (hlk hl)]; exact hl) hpR hj₀ hj',
      hm.proof_lkIns (hlk hl) _⟩
  | destroy ℓ R r hj hl hj' =>
    exact ⟨_, .destroy ℓ R r hj (by rw [hm.proof_lk_of (hlk hl)]; exact hl) hj', hm.proof_lkDel (hlk hl)⟩

theorem TAct.proof_dom_sub {T T' : Tbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {l : SSA.Pool.Lbl 𝔸 W Fml}
    (h : TAct sem T p l T' p') : T'.lk.dom ∪ T'.th.dom ⊆ T.lk.dom ∪ T.th.dom ∪ l.made := by
  intro b hb
  have key : ∀ {a : 𝔸} {x : _}, T.th.val a = some x → a ∈ T.lk.dom ∪ T.th.dom ∪ l.made :=
    fun hx => Finset.mem_union_left _ (Finset.mem_union_right _ (FMap.mem_dom_of_eq_some hx))
  have keyl : ∀ {a : 𝔸} {x : _}, T.lk.val a = some x → a ∈ T.lk.dom ∪ T.th.dom ∪ l.made :=
    fun hx => Finset.mem_union_left _ (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hx))
  have old : b ∈ T.lk.dom ∪ T.th.dom → b ∈ T.lk.dom ∪ T.th.dom ∪ l.made :=
    fun h => Finset.mem_union_left _ h
  cases h with
  | fork a Q ha hj =>
    simp only [Tbl.thIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hb
    rcases hb with hb | rfl | hb
    · exact old (Finset.mem_union_left _ hb)
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact old (Finset.mem_union_right _ hb)
  | stop a Q pq ha hpq hj =>
    simp only [Tbl.thIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hb
    rcases hb with hb | rfl | hb
    · exact old (Finset.mem_union_left _ hb)
    · exact key ha
    · exact old (Finset.mem_union_right _ hb)
  | join a Q pq hj ha hj' =>
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hb
    rcases hb with hb | ⟨-, hb⟩
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)
  | detach a Q e hj hQ ha he =>
    simp only [Tbl.thDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hb
    rcases hb with hb | ⟨-, hb⟩
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)
  | newlock ℓ R pR hPr hl hpR hj hj' =>
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hb
    rcases hb with (rfl | hb) | hb
    · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)
  | acquire ℓ cl r hh hj hl hj₁ hj' =>
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hb
    rcases hb with (rfl | hb) | hb
    · exact keyl hl
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)
  | release ℓ cl pR hh hj hl hpR hj₀ hj' =>
    simp only [Tbl.lkIns, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at hb
    rcases hb with (rfl | hb) | hb
    · exact keyl hl
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)
  | destroy ℓ R r hj hl hj' =>
    simp only [Tbl.lkDel, FMap.dom_erase, Finset.mem_union, Finset.mem_erase] at hb
    rcases hb with ⟨-, hb⟩ | hb
    · exact old (Finset.mem_union_left _ hb)
    · exact old (Finset.mem_union_right _ hb)

end

theorem LibMg.proof_mgRel {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : LibMg ρ o m) : MgRel o.priv o.pool ρ m :=
  ⟨h.pool, h.tok, h.out, h.rest, h.lk, h.th⟩

theorem MgRel.proof_libMg {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {Q : Type u} {ρ m : Cfg 𝔸 S W Fml X} {o : LibSt 𝔸 S W Fml X Q}
    (h : MgRel o.priv o.pool ρ m) : LibMg ρ o m :=
  ⟨h.pool, h.tok, h.out, h.rest, h.tbl.1, h.tbl.2⟩

theorem MgRel.proof_setThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.pool.val t = none)
    (c : Tree (thrSigF 𝔸 Fml S).R X) (p : Part 𝔸 W Fml) :
    MgRel P σ₂ (ρ.setThr t c p) (m.setThr t c p) :=
  { h with pool := h.pool.insert_left ht _ }

theorem MgRel.proof_dropThr {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.pool.val t = none) :
    MgRel P σ₂ (ρ.dropThr t) (m.dropThr t) :=
  { h with pool := h.pool.erase_left ht }

theorem MgRel.proof_setTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.tok.val t = none) (Q : Fml) :
    MgRel P σ₂ (ρ.setTok t Q) (m.setTok t Q) :=
  { h with tok := h.tok.insert_left ht _ }

theorem MgRel.proof_dropTok {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.tok.val t = none) :
    MgRel P σ₂ (ρ.dropTok t) (m.dropTok t) :=
  { h with tok := h.tok.erase_left ht }

theorem MgRel.proof_putOut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.out.val t = none) (x : X)
    (p : Part 𝔸 W Fml) : MgRel P σ₂ (ρ.putOut t x p) (m.putOut t x p) :=
  { h with out := h.out.insert_left ht _ }

theorem MgRel.proof_dropOut {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {t : 𝔸} (ht : σ₂.out.val t = none) :
    MgRel P σ₂ (ρ.dropOut t) (m.dropOut t) :=
  { h with out := h.out.erase_left ht }

theorem MgRel.proof_setRest {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {r r' : Part 𝔸 W Fml} (hr : Join r σ₂.rest r') :
    MgRel P σ₂ (ρ.setRest r) (m.setRest r') :=
  { h with rest := hr }

theorem MgRel.proof_withTbl {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {P : Finset 𝔸} {σ₂ : Cfg 𝔸 S W Fml X}
    {ρ : Cfg 𝔸 S W Fml X} {m : Cfg 𝔸 S W Fml X}
    (h : MgRel P σ₂ ρ m) {T Tm : Tbl 𝔸 W Fml} (hT : TblMg P σ₂.toTbl T Tm) :
    MgRel P σ₂ (ρ.withTbl T) (m.withTbl Tm) :=
  { h with tbl := hT }

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem Step.proof_carryMg {P : Finset 𝔸} {σ₂ ρ ρ' m : Cfg 𝔸 S W Fml X} {g gm z z' : Part 𝔸 W Fml}
    {t : 𝔸} {B N : Finset 𝔸} (h : Step M sem ρ g t B N ρ') (hR : MgRel P σ₂ ρ m)
    (hP : Disjoint P (ρ.lk.dom ∪ ρ.th.dom ∪ ρ.pool.dom))
    (hB : Disjoint B (P ∪ σ₂.pool.dom ∪ σ₂.out.dom ∪ σ₂.tok.dom))
    (hz : BigJoin (ρ.part g) ρ.slots z) (hz' : BigJoin (m.part gm) m.slots z')
    (hz1 : z'.1 = z.1) (hzB : ∀ b ∈ B, b ∉ z'.2.2.2.dom) (hmo : Disjoint m.pool.dom m.out.dom) :
    ∃ m', Step M sem m gm t B N m' ∧ MgRel P σ₂ ρ' m' := by
  have hPt : Disjoint P (ρ.lk.dom ∪ ρ.th.dom) :=
    hP.mono_right Finset.subset_union_left
  have hidP : ∀ {a}, a ∈ ρ.pool.dom → a ∉ P := fun ha hP' =>
    Finset.disjoint_left.1 hP hP' (Finset.mem_union_right _ ha)
  have hBP : ∀ {a}, a ∈ B → a ∉ P ∧ a ∉ σ₂.pool.dom ∧ a ∉ σ₂.out.dom ∧ a ∉ σ₂.tok.dom :=
    fun ha => by
      have := Finset.disjoint_left.1 hB ha
      simp only [Finset.mem_union, not_or] at this
      exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  have hsel : ∀ {c p}, ρ.pool.val t = some (c, p) → m.pool.val t = some (c, p) ∧
      σ₂.pool.val t = none ∧ t ∉ P := fun ht =>
    ⟨hR.pool.left ht, hR.pool.right_none ht, hidP (FMap.mem_dom_of_eq_some ht)⟩
  have hnode : ∀ {l : SSA.Pool.Lbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml},
      TAct sem ρ.toTbl p l T' p' → (∀ n ∈ l.made, n ∈ B) →
      ∃ Tm', TAct sem m.toTbl p l Tm' p' ∧ TblMg P σ₂.toTbl T' Tm' := fun hact hmade =>
    (TAct.proof_mg hact) hR.tbl (fun n hn => (hBP (hmade n hn)).1) hPt
  cases h with
  | @base k v κ p e zb B b w' h' ht he hpe hact hj' =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    have hzb : BigJoin (ρ.part g) ρ.slots zb := by
      have h1 := BigJoin.put (Finset.notMem_erase _ _) he
        (show Join (ρ.part g (.thr t)) e zb by rw [Cfg.part_thr_of ht]; exact hpe)
      rwa [Finset.insert_erase (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)),
        Function.update_eq_self] at h1
    obtain rfl := hzb.func hz
    obtain ⟨e', he', hpe'⟩ := Cfg.take_thr hz' hmt
    have he1 : e'.1 = e.1 := join_cancel (join_comm hpe'.1) (by rw [hz1]; exact join_comm hpe.1)
    have hact' : M.ActStep ⟨k, v⟩ z'.1 B b w' := by rw [hz1]; exact hact
    have hj'' : Join h' e'.1 w' := by rw [he1]; exact hj'
    refine ⟨_, (Step.base hmt he' hpe' hact' hj'').cast rfl (by rw [hz1]) rfl,
      hR.proof_setThr hσt _ _⟩
  | @fork P' Q κ p pc pp pp' zf a T' ht hP' hpc hsplit hap hao hact hzf haz =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨haP, haσ, haσo, haσk⟩ := hBP (Finset.mem_singleton_self a)
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => hn)
    have hap' : a ∉ m.pool.dom := fun hm => (hR.pool.mem_dom.1 hm).elim hap haσ
    have hao' : a ∉ m.out.dom := fun hm => (hR.out.mem_dom.1 hm).elim hao haσo
    refine ⟨_, Step.fork hmt hP' hpc hsplit hap' hao' hact' hz'
      (hzB a (Finset.mem_singleton_self a)), ?_⟩
    exact ((((hR.proof_setThr (FMap.not_mem_dom_iff.1 haσ) _ _).proof_withTbl hT').proof_setThr hσt _ _).proof_setTok
      (FMap.not_mem_dom_iff.1 haσk) Q)
  | @stop κ p Q ht htk hth hpQ =>
    obtain ⟨hmt, hσt, htP⟩ := hsel ht
    have hth' : m.th.val t = some (Q, .running) := by rw [hR.tbl.proof_th_of htP]; exact hth
    refine ⟨_, Step.stop hmt (hR.tok.left htk) hth' hpQ, ?_⟩
    exact (((hR.proof_withTbl (hR.tbl.proof_thIns htP _)).proof_dropThr hσt).proof_dropTok (hR.tok.right_none htk))
  | @stopRest κ p r' Q ht htk hpQ hth hr =>
    obtain ⟨hmt, hσt, htP⟩ := hsel ht
    have hth' : m.th.val t = none := by rw [hR.tbl.proof_th_of htP]; exact hth
    obtain ⟨r'', hr''⟩ := bigJoin_join (i := Slot.thr t) (j := Slot.rest)
      (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hmt)) Cfg.rest_mem_slots (by simp) hz'
    rw [Cfg.part_thr_of hmt] at hr''
    obtain ⟨pr₁, hpr₁, hj⟩ := join_assoc' hr'' hR.rest
    obtain rfl := join_func hr hpr₁
    exact ⟨_, Step.stopRest hmt (hR.tok.left htk) hpQ hth' hr'',
      ((hR.proof_dropThr hσt).proof_setRest hj).proof_dropTok (hR.tok.right_none htk)⟩
  | @ret x p ht =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    have hmo' : m.out.val t = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hmo (FMap.mem_dom_of_eq_some hmt) hm
    exact ⟨_, Step.ret hmt, (hR.proof_dropThr hσt).proof_putOut (hR.out.none_iff.1 hmo').2 x p⟩
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simp [Lbl.made] at hn)
    exact ⟨_, Step.join hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩
  | @detach a κ p p' T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simp [Lbl.made] at hn)
    exact ⟨_, Step.detach hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩
  | @newlock Rf κ p r p' ℓ T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simpa [Lbl.made] using hn)
    exact ⟨_, Step.newlock hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simp [Lbl.made] at hn)
    exact ⟨_, Step.acquire hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simp [Lbl.made] at hn)
    exact ⟨_, Step.release hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨hmt, hσt, -⟩ := hsel ht
    obtain ⟨Tm', hact', hT'⟩ := hnode hact (fun n hn => by simp [Lbl.made] at hn)
    exact ⟨_, Step.destroy hmt hact', (hR.proof_withTbl hT').proof_setThr hσt _ _⟩

end

theorem Mix.proof_supports {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
    {β : Type*} [MulAction (FinPerm 𝔸) β] {m m₁ m₂ : FMap 𝔸 β} {s : Set 𝔸}
    (h : Mix m m₁ m₂) (h₁ : Supports s m₁) (h₂ : Supports s m₂) : Supports s m := fun π hπ => by
  have h' := h.smul π
  rw [h₁ π hπ, h₂ π hπ] at h'
  exact h'.func h

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem Spl.proof_supports {σ σ₁ σ₂ : Cfg 𝔸 S W Fml X} {s : Set 𝔸} (h : Spl σ σ₁ σ₂)
    (h₁ : Supports s σ₁) (h₂ : Supports s σ₂) : Supports s σ := by
  obtain ⟨t₁, p₁, o₁, r₁, k₁⟩ := Cfg.supports_iff.1 h₁
  obtain ⟨t₂, p₂, o₂, r₂, k₂⟩ := Cfg.supports_iff.1 h₂
  refine Cfg.supports_iff.2 ⟨Tbl.supports_iff.2 ⟨(Mix.proof_supports h.lk) (Tbl.supports_iff.1 t₁).1
    (Tbl.supports_iff.1 t₂).1, (Mix.proof_supports h.th) (Tbl.supports_iff.1 t₁).2 (Tbl.supports_iff.1 t₂).2⟩,
    (Mix.proof_supports h.pool) p₁ p₂, (Mix.proof_supports h.out) o₁ o₂, fun π hπ => ?_, (Mix.proof_supports h.tok) k₁ k₂⟩
  have := NomSepAlg.join_smul π h.rest
  rw [r₁ π hπ, r₂ π hπ] at this
  exact join_func this h.rest

theorem proof_part_tok_dom {s : Finset 𝔸} {z : Part 𝔸 W Fml} (h : Supports (↑s : Set 𝔸) z) :
    z.2.2.2.dom ⊆ s :=
  FMap.dom_subset_of_supports fun π hπ => congrArg (fun y : Part 𝔸 W Fml => y.2.2.2) (h π hπ)

theorem proof_part_fst_supp {s : Finset 𝔸} {z : Part 𝔸 W Fml} (h : Supports (↑s : Set 𝔸) z) :
    supp (𝔸 := 𝔸) z.1 ⊆ s :=
  supp_subset fun π hπ => congrArg Prod.fst (h π hπ)

end

theorem proof_whole_fst {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
    {σ : Cfg 𝔸 S W Fml X} {g g' z z' : Part 𝔸 W Fml} (he : g.1 = g'.1)
    (hz : BigJoin (σ.part g) σ.slots z) (hz' : BigJoin (σ.part g') σ.slots z') : z.1 = z'.1 := by
  have h1 := hz.map (L' := W) Prod.fst rfl fun _ _ _ hj => (part_join_iff.1 hj).1
  have h2 := hz'.map (L' := W) Prod.fst rfl fun _ _ _ hj => (part_join_iff.1 hj).1
  refine h1.func (h2.congr fun i _ => ?_)
  cases i with
  | env => exact he.symm
  | _ => rfl

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem LibJoin.proof_whole {π : FinPerm 𝔸} {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoin M sem E G π v u m) {zm z : Part 𝔸 W Fml}
    (hzm : BigJoin (m.part (E.part v.2.2.env)) m.slots zm)
    (hz : BigJoin (v.2.1.part ((SSA.SC.Pool.Env.liberal M sem E fun _ => False).part v.2.2)) v.2.1.slots z) :
    zm.1 = z.1 := by
  have hspl := (LibMg.proof_spl h.mg) h.old
  have h1 := (hspl.proof_prod_iff h.libProd).1 hzm
  exact proof_whole_fst (g := v.2.2.prod) (g' := (SSA.SC.Pool.Env.liberal M sem E fun _ => False).part v.2.2) rfl h1 hz

theorem Step.proof_learnt (hI : M.NoInvent) {σ σ' : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {t : 𝔸}
    {B N s : Finset 𝔸} (h : Step M sem σ g t B N σ') (hσ : Supports (↑s : Set 𝔸) σ)
    (hz : BigJoin (σ.part g) σ.slots z) : N ⊆ s ∪ supp z.1 ∪ B := by
  cases h with
  | @base k v κ p e zb B b w' h' ht he hpe hact hj' =>
    have hzb : BigJoin (σ.part g) σ.slots zb := by
      have h1 := BigJoin.put (Finset.notMem_erase _ _) he
        (show Join (σ.part g (.thr t)) e zb by rw [Cfg.part_thr_of ht]; exact hpe)
      rwa [Finset.insert_erase (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)),
        Function.update_eq_self] at h1
    obtain rfl := hzb.func hz
    obtain ⟨hts, hc, -⟩ := Cfg.supports_thr hσ ht
    have hv : supp (𝔸 := 𝔸) v ⊆ s := supp_subset (Machine.supports_arg
      (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k) (v := v) (Tree.supports_node_act hc))
    obtain ⟨O, hO, hmem, -, -⟩ := hact
    have hres := hI ⟨k, v⟩ zb.1 O hO _ hmem
    rw [Res.supp_mk, ActSig.supp_act] at hres
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (Or.inr ha)
    · by_cases haB : a ∈ B
      · exact Or.inr haB
      · have := hres (Finset.mem_sdiff.2 ⟨ha, haB⟩)
        simp only [Finset.mem_union] at this
        rcases this with h1 | h1
        · exact Or.inl (Or.inl (hv h1))
        · exact Or.inl (Or.inr h1)
  | fork _ _ _ _ _ _ _ _ _ => exact Finset.subset_union_right
  | newlock _ _ => exact Finset.subset_union_right
  | stop _ _ _ _ => exact Finset.empty_subset _
  | stopRest _ _ _ _ _ => exact Finset.empty_subset _
  | ret _ => exact Finset.empty_subset _
  | detach _ _ => exact Finset.empty_subset _
  | release _ _ => exact Finset.empty_subset _
  | join _ hact =>
    obtain ⟨Q, p₀, -, hth, -, -⟩ := hact.join_inv
    obtain ⟨-, -, he⟩ := Tbl.supports_th (Cfg.supports_tbl hσ) hth
    exact (ThrE.supp_of_stopped he).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  | acquire _ hact =>
    obtain ⟨cl, p₀, p₁, -, -, hlk, -, -, -⟩ := hact.acquire_inv
    obtain ⟨-, -, he⟩ := Tbl.supports_lk (Cfg.supports_tbl hσ) hlk
    exact (LockE.supp_of_free he).trans (Finset.subset_union_left.trans Finset.subset_union_left)
  | destroy _ hact =>
    obtain ⟨R, p₀, -, hlk, -, -⟩ := hact.destroy_inv
    obtain ⟨-, -, he⟩ := Tbl.supports_lk (Cfg.supports_tbl hσ) hlk
    exact (LockE.supp_of_free he).trans (Finset.subset_union_left.trans Finset.subset_union_left)

end

theorem Step.proof_doms {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
    [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} {sem : Fml → Set (Part 𝔸 W Fml)}
    [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
    {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g t B N σ') :
    σ'.pool.dom ∪ σ'.out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B ∧
      σ'.lk.dom ∪ σ'.th.dom ⊆ σ.lk.dom ∪ σ.th.dom ∪ B := by
  have node : ∀ {l : SSA.Pool.Lbl 𝔸 W Fml} {p p' : Part 𝔸 W Fml} {T' : Tbl 𝔸 W Fml}
      {c : Tree (thrSigF 𝔸 Fml S).R X}, σ.pool.val t = some (c, p) → TAct sem σ.toTbl p l T' p' →
      l.made ⊆ B → ∀ c' p'', ((σ.withTbl T').setThr t c' p'').pool.dom ∪
        ((σ.withTbl T').setThr t c' p'').out.dom ⊆ σ.pool.dom ∪ σ.out.dom ∪ B ∧
        ((σ.withTbl T').setThr t c' p'').lk.dom ∪ ((σ.withTbl T').setThr t c' p'').th.dom ⊆
          σ.lk.dom ∪ σ.th.dom ∪ B := by
    intro l p p' T' c ht hact hmade c' p''
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have hsm := FMap.mem_dom_of_eq_some ht
      simp only [Cfg.setThr, Cfg.withTbl, FMap.dom_insert, Finset.mem_union, Finset.mem_insert]
        at ha ⊢
      rcases ha with (rfl | ha) | ha <;> tauto
    · have h1 := (TAct.proof_dom_sub hact) (show a ∈ T'.lk.dom ∪ T'.th.dom from ha)
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (hmade h1)
  cases h with
  | base ht _ _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha⟩
    have hsm := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto
  | @fork P Q κ p pc pp pp' z a T' ht _ _ _ _ _ hact _ _ =>
    refine ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have hsm := FMap.mem_dom_of_eq_some ht
      simp only [Cfg.setThr, Cfg.setTok, Cfg.withTbl, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hb ⊢
      rcases hb with (rfl | rfl | hb) | hb <;> tauto
    · have h1 := (TAct.proof_dom_sub hact) (show b ∈ T'.lk.dom ∪ T'.th.dom from hb)
      simp only [Finset.mem_union, Lbl.made, Finset.mem_singleton] at h1 ⊢
      tauto
  | stop ht _ hth _ =>
    refine ⟨fun a ha => ?_, fun a ha => ?_⟩
    · simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha ⊢
      tauto
    · have hm := FMap.mem_dom_of_eq_some hth
      simp only [Cfg.dropThr, Cfg.dropTok, Cfg.withTbl, Tbl.thIns, FMap.dom_insert,
        Finset.mem_union, Finset.mem_insert] at ha ⊢
      rcases ha with ha | rfl | ha <;> tauto
  | stopRest ht _ _ _ _ =>
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha⟩
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto
  | ret ht =>
    refine ⟨fun a ha => ?_, fun a ha => Finset.mem_union_left _ ha⟩
    have hsm := FMap.mem_dom_of_eq_some ht
    simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha <;> tauto
  | join ht hact => exact node ht hact (by simp [Lbl.made]) _ _
  | detach ht hact => exact node ht hact (by simp [Lbl.made]) _ _
  | newlock ht hact => exact node ht hact (by simp [Lbl.made]) _ _
  | acquire ht hact => exact node ht hact (by simp [Lbl.made]) _ _
  | release ht hact => exact node ht hact (by simp [Lbl.made]) _ _
  | destroy ht hact => exact node ht hact (by simp [Lbl.made]) _ _

section

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {E : SSA.Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}

theorem proof_libJoinX_step (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hN : E.Named G) {π : FinPerm 𝔸} {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × LibSt 𝔸 S W Fml X E.Q}
    {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} {m : Cfg 𝔸 S W Fml X}
    (h : LibJoinX M sem E G π v u m) (hs : (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).step v v') :
    ∃ (π' : FinPerm 𝔸) (u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (m' : Cfg 𝔸 S W Fml X),
      (sys M sem E).step u u' ∧ LibJoinX M sem E G π' v' u' m' := by
  obtain ⟨D, ρ, o⟩ := v
  obtain ⟨U, um, uq⟩ := u
  have hb := h.base
  have hKS' := hb.knownS.step hW hs
  obtain ⟨s, hsD, hGs, hsρ, hsp, hse, hsf⟩ := h.freeX
  have hoD := LibSt.supports_iff.1 hb.knownS.state
  have hGD : G ⊆ D := hGs.trans hsD
  have hum : um = π • m := hb.pool
  have huq : uq = π • o.env := hb.env
  subst hum huq
  cases hs with
  | @mk _ _ ρ' _ t B N z hF hst hd =>
    have hspl := (LibMg.proof_spl hb.mg) hb.old
    have hmD : Supports (↑D : Set 𝔸) m := hspl.proof_supports hb.knownS.pool hoD.1
    obtain ⟨zm, hFm⟩ := hb.fitM
    have hz1 : zm.1 = z.1 := (LibJoin.proof_whole hb) hFm.prod hF.prod
    have hEpD : Supports (↑D : Set 𝔸) (E.part o.env) :=
      supports_iff_supp.2 (hN.supp_part hGD hoD.2.2.1)
    have hzmD : Supports (↑D : Set 𝔸) zm := Cfg.supports_prod hmD hEpD hFm.prod
    have hBD : Disjoint B D := hd.mono_right Finset.subset_union_left
    have hzB : ∀ b ∈ B, b ∉ zm.2.2.2.dom := fun b hbB hm =>
      Finset.disjoint_left.1 hBD hbB (proof_part_tok_dom hzmD hm)
    obtain ⟨-, hop, hoo, -, hok⟩ := Cfg.supports_iff.1 hoD.1
    have hB' : Disjoint B (o.priv ∪ o.pool.pool.dom ∪ o.pool.out.dom ∪ o.pool.tok.dom) :=
      hBD.mono_right (Finset.union_subset (Finset.union_subset (Finset.union_subset hoD.2.2.2.2
        (FMap.dom_subset_of_supports hop)) (FMap.dom_subset_of_supports hoo))
        (FMap.dom_subset_of_supports hok))
    have hP : Disjoint o.priv (ρ.lk.dom ∪ ρ.th.dom ∪ ρ.pool.dom) :=
      Finset.disjoint_union_right.2 ⟨hb.old.2,
        h.privIds.mono_right Finset.subset_union_left⟩
    obtain ⟨m', hsm, hR'⟩ := (Step.proof_carryMg hst) (LibMg.proof_mgRel hb.mg) hP hB' hF.prod hFm.prod hz1 hzB hFm.out
    have hstepI : (sys M sem E).step (D, m, o.env) (D ∪ N ∪ supp zm.1, m', o.env) :=
      EStep.mk hFm hsm (by rw [hz1]; exact hd)
    obtain ⟨π', u', hπ', hT, hu1, hu2⟩ :=
      proof_transfer_step hE hsem hN (U := U) (π := π) hGD hmD hoD.2.2.1 hb.fixG hstepI
    -- the names of the source after the step
    have hzms : Supports (↑s : Set 𝔸) zm := Cfg.supports_prod (hspl.proof_supports hsρ hsp)
      (supports_iff_supp.2 (hN.supp_part hGs hse)) hFm.prod
    have hNs : N ⊆ s ∪ B := by
      intro a ha
      have h1 := (Step.proof_learnt hI hst) hsρ hF.prod ha
      rw [← hz1] at h1
      simp only [Finset.mem_union] at h1 ⊢
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl h1
      · exact Or.inl (proof_part_fst_supp hzms h1)
      · exact Or.inr h1
    have hBf : Disjoint B o.free := hBD.mono_right hoD.2.2.2.1
    have hBp : Disjoint B o.priv := hBD.mono_right hoD.2.2.2.2
    obtain ⟨hids, htbl⟩ := (Step.proof_doms hst)
    have hfreeX : ∃ s' : Finset 𝔸, s' ⊆ D ∪ N ∪ supp z.1 ∧ G ⊆ s' ∧ Supports (↑s' : Set 𝔸) ρ' ∧
        Supports (↑s' : Set 𝔸) o.pool ∧ Supports (↑s' : Set 𝔸) o.env ∧ Disjoint s' o.free := by
      refine ⟨s ∪ N, Finset.union_subset (hsD.trans (Finset.subset_union_left.trans
        Finset.subset_union_left)) (Finset.subset_union_right.trans Finset.subset_union_left),
        hGs.trans Finset.subset_union_left, hst.supports hW hsρ,
        hsp.mono (Finset.coe_subset.2 Finset.subset_union_left),
        hse.mono (Finset.coe_subset.2 Finset.subset_union_left), ?_⟩
      refine Finset.disjoint_union_left.2 ⟨hsf, ?_⟩
      exact (Finset.disjoint_of_subset_left hNs (Finset.disjoint_union_left.2 ⟨hsf, hBf⟩))
    refine ⟨π', u', m', hT, ⟨⟨hπ', hR'.proof_libMg, hu1, hu2, hst.fits ⟨z, hF⟩, hsm.fits ⟨zm, hFm⟩,
      hb.libProd, hKS', hb.knownT.step hW hT, ?_, ⟨hb.old.1, ?_⟩⟩, hfreeX, ?_⟩⟩
    · obtain ⟨s', -, -, h1, h2, h3, h4⟩ := hfreeX
      exact ⟨s', h1, h2, h3, h4⟩
    · exact Finset.disjoint_of_subset_right htbl (Finset.disjoint_union_right.2 ⟨hb.old.2, hBp.symm⟩)
    · exact Finset.disjoint_of_subset_right hids
        (Finset.disjoint_union_right.2 ⟨h.privIds, hBp.symm⟩)

end

end SSA.V6807f849.SC.Pool
