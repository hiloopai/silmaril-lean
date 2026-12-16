module

public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuckLaw.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolStuckLaw.lean
   Revision e62cbca451533ba53a47f62ce5b214cf3ce59a7f. See docs/ssa/ssa-v2/krishnaswami-bridge.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}

theorem proof_join_cell {ℓ : 𝔸} {c₁ c₂ c : LCell Fml} (h : Cell.cjoin c₁ c₂ c) :
    Join (cell W ℓ c₁) (cell W ℓ c₂) (cell W ℓ c) :=
  part_join_iff.2 ⟨join_emp _, join_emp _, FMap.join_iff.2 fun x => by
    by_cases hx : x = ℓ
    · subst hx
      show OJoin ((FMap.single x c₁).val x) ((FMap.single x c₂).val x)
        ((FMap.single x c).val x)
      rw [FMap.val_single_self, FMap.val_single_self, FMap.val_single_self]
      exact OJoin.some_some_iff.2 ⟨c, h, rfl⟩
    · show OJoin ((FMap.single ℓ c₁).val x) ((FMap.single ℓ c₂).val x)
        ((FMap.single ℓ c).val x)
      rw [FMap.val_single_of_ne hx, FMap.val_single_of_ne hx, FMap.val_single_of_ne hx]
      exact OJoin.none_left _, join_emp _⟩

theorem proof_supports_cell {D : Finset 𝔸} {ℓ : 𝔸} {c : LCell Fml} (hℓ : ℓ ∈ D)
    (hc : supp c.fml ⊆ D) : Supports (↑D : Set 𝔸) (cell W ℓ c) :=
  supports_pair (fun π _ => NomSepAlg.smul_emp π)
    (supports_pair FMap.supports_empty
      (supports_pair (FMap.supports_single (Finset.mem_coe.2 hℓ)
        (fun π hπ => LCell.ext rfl rfl (supports_iff_supp.2 hc π hπ))) FMap.supports_empty))

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fitsAt_held {ℓ t : 𝔸} {R : Fml} (hR : Precise sem R)
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    FitsAt sem (Cfg.one (heldTbl ℓ R) t c (cell W ℓ (halfCell false R)) none)
      (cell W ℓ (halfCell true R)) (cell W ℓ (LCell.full true R)) := by
  have hs : (Cfg.one (heldTbl ℓ R) t c (cell W ℓ (halfCell false R)) none :
      Cfg 𝔸 S W Fml X).slots =
      insert Slot.rest (insert Slot.env (insert (Slot.lock ℓ) {Slot.thr t})) := by
    ext i
    simp [Cfg.slots, Cfg.one, heldTbl, tokOne]
    tauto
  have hlk : (Cfg.one (heldTbl ℓ R) t c (cell W ℓ (halfCell false R)) none :
      Cfg 𝔸 S W Fml X).lk.val ℓ = some (R, .held) := FMap.val_single_self _ _
  refine ⟨?_, ⟨fun a => rfl, fun x => ?_, fun a Q h => ?_, fun a Q p h => ?_⟩,
    ⟨fun x R' r h => ?_, fun a Q p h => ?_, fun x e h => ?_⟩, ?_⟩
  · rw [hs]
    have h1 := BigJoin.singleton ((Cfg.one (heldTbl ℓ R) t c (cell W ℓ (halfCell false R)) none :
      Cfg 𝔸 S W Fml X).part (cell W ℓ (halfCell true R))) (Slot.thr t)
    rw [Cfg.part_thr_of (e := (c, cell W ℓ (halfCell false R))) (FMap.val_single_self _ _)] at h1
    have h2 := BigJoin.insert (i := Slot.lock ℓ) (by simp) h1
      (by rw [Cfg.part_lock_of hlk]; exact join_comm (join_emp _))
    have h3 := BigJoin.insert (i := Slot.env) (by simp) h2 (proof_join_cell (cjoin_half R))
    exact BigJoin.insert (i := Slot.rest) (by simp) h3 (join_comm (join_emp _))
  · by_cases hx : x = ℓ
    · subst hx
      show (FMap.single x (LCell.full true R)).val x = ((FMap.single x (R, LockE.held)).val x).map _
      rw [FMap.val_single_self, FMap.val_single_self]
      rfl
    · show (FMap.single ℓ (LCell.full true R)).val x = ((FMap.single ℓ (R, LockE.held)).val x).map _
      rw [FMap.val_single_of_ne hx, FMap.val_single_of_ne hx]
      rfl
  · cases h
  · cases h
  · by_cases hx : x = ℓ
    · subst hx
      have h' : (FMap.single x (R, (LockE.held : LockE (Part 𝔸 W Fml)))).val x =
          some (R', .free r) := h
      rw [FMap.val_single_self] at h'
      cases h'
    · have h' : (FMap.single ℓ (R, (LockE.held : LockE (Part 𝔸 W Fml)))).val x =
          some (R', .free r) := h
      rw [FMap.val_single_of_ne hx] at h'
      cases h'
  · cases h
  · by_cases hx : x = ℓ
    · subst hx
      have h' : (FMap.single x (R, (LockE.held : LockE (Part 𝔸 W Fml)))).val x = some e := h
      rw [FMap.val_single_self] at h'
      cases h'
      exact hR
    · have h' : (FMap.single ℓ (R, (LockE.held : LockE (Part 𝔸 W Fml)))).val x = some e := h
      rw [FMap.val_single_of_ne hx] at h'
      cases h'
  · show Disjoint _ (∅ : Finset 𝔸)
    exact Finset.disjoint_empty_right _

theorem proof_start_held {ℓ t : 𝔸} {R : Fml} {D : Finset 𝔸} (hℓ : ℓ ∈ D) (ht : t ∈ D)
    (hRD : supp R ⊆ D) :
    Start (Env.still X (cell W ℓ (halfCell true R))) D (heldTbl ℓ R) t
      (cell W ℓ (halfCell false R)) none PUnit.unit :=
  ⟨Env.still_named (supp_subset (proof_supports_cell hℓ hRD)), ht,
    Tbl.supports_iff.2 ⟨FMap.supports_single (Finset.mem_coe.2 hℓ)
      (supports_pair (supports_iff_supp.2 hRD) (fun _ _ => rfl)), FMap.supports_empty⟩,
    supp_subset (proof_supports_cell hℓ hRD), fun _ h => (nomatch h), fun _ _ => rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_stuckAt_acquire_held {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t ℓ : 𝔸}
    {R : Fml} {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hT : T.lk.val ℓ = some (R, .held))
    (hE : ∀ B N l acc q', ¬ E.move q B N l acc q') :
    StuckAt M sem E D (Cfg.one T t (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o) q q := by
  have ht : (Cfg.one T t (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p) := FMap.val_single_self _ _
  refine ⟨D, _, Sys.Reach.refl _, ?_, ?_, ?_⟩
  · show (FMap.single t _).dom ≠ ∅
    rw [FMap.dom_single]
    exact Finset.singleton_ne_empty t
  · rintro ⟨s, p', hs⟩
    by_cases hst : s = t
    · subst hst
      rw [ht] at hs
      exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj hs)).1.symm
    · rw [show (Cfg.one T t (Tree.node ⟨.inr .acquire, ℓ⟩ κ) p o : Cfg 𝔸 S W Fml X).pool.val s =
        none from FMap.val_single_of_ne hst _] at hs
      cases hs
  · rintro s' (hs | ⟨acc, hm⟩)
    · cases hs with
      | @mk _ _ σ' _ s B N z hF hst hd =>
        have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
        obtain rfl := Finset.mem_singleton.1 hmem
        obtain ⟨r, p', T', -, -, hact, -⟩ := hst.acquire_inv ht
        cases hact with
        | acquire _ cl _ _ _ hfree _ _ =>
          have hfree' : T.lk.val ℓ = some (cl.fml, .free r) := hfree
          rw [hT] at hfree'
          cases hfree'
    · cases hm with
      | mk _ hmE _ _ _ => exact hE _ _ _ _ _ hmE

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_stuckAt_ret {g : Part 𝔸 W Fml} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml}
    (hfit : Fits sem (Cfg.one T t (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) p o) g) :
    ¬ StuckAt M sem (Env.still X g) D (Cfg.one T t (Tree.ret x) p o) PUnit.unit PUnit.unit := by
  rintro ⟨D', σ', hr, hne, hdead⟩
  have ht : (Cfg.one T t (Tree.ret x) p o : Cfg 𝔸 S W Fml X).pool.val t = some (Tree.ret x, p) :=
    FMap.val_single_self _ _
  have key : ∀ u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X g).Q,
      (sys M sem (Env.still X g)).Reach u u' →
      (u.2.1 = Cfg.one T t (Tree.ret x) p o ∨ u.2.1.pool.dom = ∅) →
      (u'.2.1 = Cfg.one T t (Tree.ret x) p o ∨ u'.2.1.pool.dom = ∅) := by
    intro u u' h
    induction h with
    | refl => exact id
    | tail _ htr ih =>
      intro h0
      rcases htr with hs | ⟨acc, hm⟩
      · cases hs with
        | @mk _ σ₁ σ₂ _ s B N z hF hst hd =>
          rcases ih h0 with e | e
          · have e' : σ₁ = Cfg.one T t (Tree.ret x) p o := e
            subst e'
            have hmem : s ∈ ({t} : Finset 𝔸) := hst.mem_pool
            obtain rfl := Finset.mem_singleton.1 hmem
            obtain ⟨-, -, rfl⟩ := hst.ret_inv ht
            right
            show ((FMap.single s (Tree.ret x, p)).erase s).dom = ∅
            rw [FMap.dom_erase, FMap.dom_single, Finset.erase_singleton]
          · have hmem := hst.mem_pool
            have e' : σ₁.pool.dom = ∅ := e
            rw [e'] at hmem
            exact absurd hmem (Finset.notMem_empty _)
      · cases hm with
        | mk _ hmE _ _ _ => exact hmE.elim
  rcases key _ _ hr (Or.inl rfl) with e | e
  · have e' : σ' = Cfg.one T t (Tree.ret x) p o := e
    subst e'
    obtain ⟨z, hF⟩ := hfit
    exact hdead.2 _ (Or.inl (EStep.mk (part := (Env.still X g).part) (q := PUnit.unit)
      (D := D') hF (Step.ret ht) (Finset.disjoint_empty_left _)))
  · exact hne e

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_not_showsStuckS_acquire_release {R : Fml} (hR : Precise sem R) (ℓ : 𝔸) (x : X)
    (s : Finset 𝔸) :
    ¬ ShowsStuckS M sem (fun _ => ∅) s
      (acquireN ℓ (releaseN ℓ (Tree.ret x) : Tree (thrSigF 𝔸 Fml S).R X)) (Tree.ret x)
      (cell W ℓ (halfCell false R)) := by
  intro h
  obtain ⟨t, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  let D : Finset 𝔸 := s ∪ insert t (insert ℓ (supp R))
  have hℓ : ℓ ∈ D := Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have ht : t ∈ D := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hRD : supp R ⊆ D := fun a ha =>
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
  have hfit := proof_fitsAt_held (S := S) (X := X) (t := t) (ℓ := ℓ) hR
  have hst := h (Env.still X (cell W ℓ (halfCell true R))) D PUnit.unit t (heldTbl ℓ R) none
    Finset.subset_union_left (proof_start_held hℓ ht hRD) (stopOk_empty _) ⟨_, hfit _⟩ PUnit.unit
    (proof_stuckAt_acquire_held (R := R) (FMap.val_single_self _ _) (fun _ _ _ _ _ h => h))
  exact proof_not_stuckAt_ret ⟨_, hfit _⟩ hst

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_join_cell_cell2 {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (cℓ cm : LCell Fml) :
    Join (cell W m cm) (cell W ℓ cℓ) (cell2 W ℓ cℓ m cm) :=
  part_join_iff.2 ⟨join_emp _, join_emp _,
    show Join (FMap.single m cm) (FMap.single ℓ cℓ) ((FMap.single m cm).insert ℓ cℓ) from
      FMap.join_single_of_not_mem (by
        rw [FMap.dom_single, Finset.mem_singleton]
        exact hℓm), join_emp _⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_join_cell2 {ℓ m : 𝔸} {a a' b b' c c' : LCell Fml} (h : Cell.cjoin a b c)
    (h' : Cell.cjoin a' b' c') :
    Join (cell2 W ℓ a m a') (cell2 W ℓ b m b') (cell2 W ℓ c m c') :=
  part_join_iff.2 ⟨join_emp _, join_emp _, FMap.join_iff.2 fun x => by
    show OJoin (((FMap.single m a').insert ℓ a).val x) (((FMap.single m b').insert ℓ b).val x)
      (((FMap.single m c').insert ℓ c).val x)
    by_cases hx : x = ℓ
    · subst hx
      rw [FMap.val_insert_self, FMap.val_insert_self, FMap.val_insert_self]
      exact OJoin.some_some_iff.2 ⟨c, h, rfl⟩
    · rw [FMap.val_insert_of_ne _ hx, FMap.val_insert_of_ne _ hx, FMap.val_insert_of_ne _ hx]
      by_cases hx' : x = m
      · subst hx'
        rw [FMap.val_single_self, FMap.val_single_self, FMap.val_single_self]
        exact OJoin.some_some_iff.2 ⟨c', h', rfl⟩
      · rw [FMap.val_single_of_ne hx', FMap.val_single_of_ne hx', FMap.val_single_of_ne hx']
        exact OJoin.none_left _, join_emp _⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_supports_cell2 {D : Finset 𝔸} {ℓ m : 𝔸} {cℓ cm : LCell Fml} (hℓ : ℓ ∈ D) (hm : m ∈ D)
    (hcℓ : supp cℓ.fml ⊆ D) (hcm : supp cm.fml ⊆ D) :
    Supports (↑D : Set 𝔸) (cell2 W ℓ cℓ m cm) :=
  supports_pair (fun π _ => NomSepAlg.smul_emp π)
    (supports_pair FMap.supports_empty
      (supports_pair (FMap.supports_insert
        (FMap.supports_single (Finset.mem_coe.2 hm)
          (fun π hπ => LCell.ext rfl rfl (supports_iff_supp.2 hcm π hπ)))
        (Finset.mem_coe.2 hℓ) (fun π hπ => LCell.ext rfl rfl (supports_iff_supp.2 hcℓ π hπ)))
        FMap.supports_empty))

theorem proof_cjoin_half_free (R : Fml) :
    Cell.cjoin (halfCell false R) (halfCell false R) (LCell.full false R) :=
  ⟨rfl, rfl, by show (1 : ℚ) = 1 / 2 + 1 / 2; norm_num, fun h => Bool.noConfusion h.1, rfl⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_tbl2_lk_left (ℓ : 𝔸) (R : Fml) (m : 𝔸) (R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val ℓ = some (R, .free emp) := FMap.val_insert_self _ _ _

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_tbl2_lk_right {ℓ m : 𝔸} (hℓm : ℓ ≠ m) (R R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val m = some (R', .held) :=
  (FMap.val_insert_of_ne _ hℓm.symm _).trans (FMap.val_single_self _ _)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_tbl2_lk_ne {ℓ m x : 𝔸} (hx : x ≠ ℓ) (hx' : x ≠ m) (R R' : Fml) :
    (tbl2 (W := W) ℓ R m R').lk.val x = none :=
  (FMap.val_insert_of_ne _ hx _).trans (FMap.val_single_of_ne hx' _)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem proof_fitsAt_two {ℓ m t : 𝔸} (hℓm : ℓ ≠ m) {R R' : Fml} (hR : Precise sem R)
    (hR' : Precise sem R') (hemp : (emp : Part 𝔸 W Fml) ∈ sem R)
    (c : Tree (thrSigF 𝔸 Fml S).R X) :
    FitsAt sem (Cfg.one (tbl2 ℓ R m R') t c (cell2 W ℓ (halfCell false R) m (halfCell false R')) none)
      (cell2 W ℓ (halfCell false R) m (halfCell true R'))
      (cell2 W ℓ (LCell.full false R) m (LCell.full true R')) := by
  have hs : (Cfg.one (tbl2 ℓ R m R') t c (cell2 W ℓ (halfCell false R) m (halfCell false R')) none :
      Cfg 𝔸 S W Fml X).slots =
      insert Slot.rest (insert Slot.env (insert (Slot.lock ℓ) (insert (Slot.lock m)
        {Slot.thr t}))) := by
    ext i
    simp [Cfg.slots, Cfg.one, tbl2, tokOne]
    tauto
  have hlkℓ : (Cfg.one (tbl2 ℓ R m R') t c (cell2 W ℓ (halfCell false R) m (halfCell false R')) none :
      Cfg 𝔸 S W Fml X).lk.val ℓ = some (R, .free emp) := proof_tbl2_lk_left ℓ R m R'
  have hlkm : (Cfg.one (tbl2 ℓ R m R') t c (cell2 W ℓ (halfCell false R) m (halfCell false R')) none :
      Cfg 𝔸 S W Fml X).lk.val m = some (R', .held) := proof_tbl2_lk_right hℓm R R'
  refine ⟨?_, ⟨fun a => rfl, fun x => ?_, fun a Q h => ?_, fun a Q p h => ?_⟩,
    ⟨fun x R₁ r h => ?_, fun a Q p h => ?_, fun x e h => ?_⟩, ?_⟩
  · rw [hs]
    have h1 := BigJoin.singleton ((Cfg.one (tbl2 ℓ R m R') t c
      (cell2 W ℓ (halfCell false R) m (halfCell false R')) none :
      Cfg 𝔸 S W Fml X).part (cell2 W ℓ (halfCell false R) m (halfCell true R'))) (Slot.thr t)
    rw [Cfg.part_thr_of (e := (c, cell2 W ℓ (halfCell false R) m (halfCell false R')))
      (FMap.val_single_self _ _)] at h1
    have h2 := BigJoin.insert (i := Slot.lock m) (by simp) h1
      (by rw [Cfg.part_lock_of hlkm]; exact join_comm (join_emp _))
    have h3 := BigJoin.insert (i := Slot.lock ℓ) (by simp [hℓm]) h2
      (by rw [Cfg.part_lock_of hlkℓ]; exact join_comm (join_emp _))
    have h4 := BigJoin.insert (i := Slot.env) (by simp) h3
      (proof_join_cell2 (proof_cjoin_half_free R) (cjoin_half R'))
    exact BigJoin.insert (i := Slot.rest) (by simp) h4 (join_comm (join_emp _))
  · show ((FMap.single m (LCell.full true R')).insert ℓ (LCell.full false R)).val x =
      ((tbl2 (W := W) ℓ R m R').lk.val x).map _
    by_cases hx : x = ℓ
    · subst hx
      rw [FMap.val_insert_self, proof_tbl2_lk_left]
      rfl
    · by_cases hx' : x = m
      · subst hx'
        rw [FMap.val_insert_of_ne _ hx, FMap.val_single_self, proof_tbl2_lk_right hℓm]
        rfl
      · rw [FMap.val_insert_of_ne _ hx, FMap.val_single_of_ne hx', proof_tbl2_lk_ne hx hx']
        rfl
  · cases h
  · cases h
  · have h' : (tbl2 (W := W) ℓ R m R').lk.val x = some (R₁, .free r) := h
    by_cases hx : x = ℓ
    · subst hx
      rw [proof_tbl2_lk_left] at h'
      cases h'
      exact hemp
    · by_cases hx' : x = m
      · subst hx'
        rw [proof_tbl2_lk_right hℓm] at h'
        cases h'
      · rw [proof_tbl2_lk_ne hx hx'] at h'
        cases h'
  · cases h
  · have h' : (tbl2 (W := W) ℓ R m R').lk.val x = some e := h
    by_cases hx : x = ℓ
    · subst hx
      rw [proof_tbl2_lk_left] at h'
      cases h'
      exact hR
    · by_cases hx' : x = m
      · subst hx'
        rw [proof_tbl2_lk_right hℓm] at h'
        cases h'
        exact hR'
      · rw [proof_tbl2_lk_ne hx hx'] at h'
        cases h'
  · show Disjoint _ (∅ : Finset 𝔸)
    exact Finset.disjoint_empty_right _

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] in
theorem Env.proof_acq_named {ℓ : 𝔸} {g₀ g₁ : Part 𝔸 W Fml} {G : Finset 𝔸} (hℓ : ℓ ∈ G)
    (hg₀ : supp g₀ ⊆ G) (hg₁ : supp g₁ ⊆ G) : (Env.acq X ℓ g₀ g₁).Named G where
  part π hπ q := by
    show cond q.down g₁ g₀ = π • cond q.down g₁ g₀
    cases q.down
    · exact (smul_eq_of_fixes_supp fun a ha => hπ a (hg₀ ha)).symm
    · exact (smul_eq_of_fixes_supp fun a ha => hπ a (hg₁ ha)).symm
  move π hπ q B N l acc q' h := by
    obtain ⟨h1, h2, rfl, rfl, rfl⟩ := h
    refine ⟨h1, h2, rfl, rfl, ?_⟩
    show MvLbl.node (Lbl.acquire (π ℓ) (π • (emp : Part 𝔸 W Fml))) = _
    rw [hπ ℓ hℓ, NomSepAlg.smul_emp]
  known q B N l acc q' h := by
    obtain ⟨-, -, rfl, rfl, -⟩ := h
    exact Finset.Subset.refl _
  made s q B N l acc q' hGs hq h := by
    obtain ⟨-, -, rfl, rfl, rfl⟩ := h
    refine ⟨fun _ _ => rfl, fun π hπ => ?_⟩
    show MvLbl.node (Lbl.acquire (π ℓ) (π • (emp : Part 𝔸 W Fml))) = _
    rw [hπ ℓ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (hGs hℓ)))),
      NomSepAlg.smul_emp]
  fresh q B N l acc q' h := by
    obtain ⟨-, -, rfl, rfl, rfl⟩ := h
    exact Finset.Subset.refl _

omit [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem proof_not_showsStuckS_acquire_acquire {R R' : Fml} (hR : Precise sem R)
    (hR' : Precise sem R') (hemp : (emp : Part 𝔸 W Fml) ∈ sem R) {ℓ m : 𝔸} (hℓm : ℓ ≠ m)
    (r : Tree (thrSigF 𝔸 Fml S).R X) (s : Finset 𝔸) :
    ¬ ShowsStuckS M sem (fun _ => ∅) s (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r))
      (cell2 W ℓ (halfCell false R) m (halfCell false R')) := by
  intro h
  obtain ⟨t, -⟩ := Infinite.exists_notMem_finset (∅ : Finset 𝔸)
  -- the names
  let D : Finset 𝔸 := s ∪ insert t (insert ℓ (insert m (supp R ∪ supp R')))
  have ht : t ∈ D := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have hℓ : ℓ ∈ D :=
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hm : m ∈ D := Finset.mem_union_right _
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  have hRD : supp R ⊆ D := fun a ha => Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ ha))))
  have hRD' : supp R' ⊆ D := fun a ha => Finset.mem_union_right _ (Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ ha))))
  -- the parts, the table and the environment
  let p : Part 𝔸 W Fml := cell2 W ℓ (halfCell false R) m (halfCell false R')
  let g₀ : Part 𝔸 W Fml := cell2 W ℓ (halfCell false R) m (halfCell true R')
  let g₁ : Part 𝔸 W Fml := cell2 W ℓ ((halfCell false R).setHeld true) m (halfCell true R')
  let T : Tbl 𝔸 W Fml := tbl2 ℓ R m R'
  let E : Env 𝔸 W Fml X := Env.acq X ℓ g₀ g₁
  let q₀ : E.Q := ULift.up false
  let q₁ : E.Q := ULift.up true
  have hfit : ∀ c : Tree (thrSigF 𝔸 Fml S).R X, FitsAt sem (Cfg.one T t c p none) (E.part q₀)
      (cell2 W ℓ (LCell.full false R) m (LCell.full true R')) := proof_fitsAt_two hℓm hR hR' hemp
  have hStart : Start E D T t p none q₀ :=
    ⟨Env.proof_acq_named hℓ (supp_subset (proof_supports_cell2 hℓ hm hRD hRD'))
        (supp_subset (proof_supports_cell2 hℓ hm hRD hRD')), ht,
      Tbl.supports_iff.2 ⟨FMap.supports_insert
        (FMap.supports_single (Finset.mem_coe.2 hm)
          (supports_pair (supports_iff_supp.2 hRD') (fun _ _ => rfl)))
        (Finset.mem_coe.2 hℓ)
        (supports_pair (supports_iff_supp.2 hRD)
          (fun π _ => congrArg LockE.free (NomSepAlg.smul_emp π))), FMap.supports_empty⟩,
      supp_subset (proof_supports_cell2 hℓ hm hRD hRD'), fun _ h => (nomatch h), fun _ _ => rfl⟩
  -- the left is stuck at `q₀`
  have hleft : StuckAt M sem E D (Cfg.one T t (acquireN ℓ (acquireN m r)) p none) q₀ q₀ := by
    have ht₀ : (Cfg.one T t (acquireN ℓ (acquireN m r)) p none : Cfg 𝔸 S W Fml X).pool.val t =
        some (acquireN ℓ (acquireN m r), p) := FMap.val_single_self _ _
    have hact : TAct sem T p (.acquire ℓ emp) (T.lkIns ℓ (R, .held))
        (cell2 W ℓ ((halfCell false R).setHeld true) m (halfCell false R')) :=
      TAct.acquire ℓ (halfCell false R) emp rfl (proof_join_cell_cell2 hℓm _ _)
        (proof_tbl2_lk_left ℓ R m R') (proof_join_cell_cell2 hℓm _ _) (join_emp _)
    have hstep := EStep.mk (M := M) (part := E.part) (q := q₀) (D := D) (hfit _)
      (Step.acquire ht₀ hact) (Finset.disjoint_empty_left _)
    refine ⟨_, _, Sys.Reach.step hstep, ?_, ?_, ?_⟩
    · show ((FMap.single t _).insert t _).dom ≠ ∅
      rw [FMap.dom_insert]
      exact Finset.insert_ne_empty _ _
    · rintro ⟨a, p', ha⟩
      have ha' : ((FMap.single t (acquireN ℓ (acquireN m r), p)).insert t
          (acquireN m r, cell2 W ℓ ((halfCell false R).setHeld true) m (halfCell false R'))).val a =
          some (⊥, p') := ha
      by_cases hat : a = t
      · subst hat
        rw [FMap.val_insert_self] at ha'
        exact Tree.bot_ne_node _ _ (Prod.mk.inj (Option.some.inj ha')).1.symm
      · rw [FMap.val_insert_of_ne _ hat, FMap.val_single_of_ne hat] at ha'
        cases ha'
    · rintro s' (hs | ⟨acc, hmv⟩)
      · cases hs with
        | @mk _ _ σ' _ a B N z hF hst hd =>
          have hmem : a ∈ insert t ({t} : Finset 𝔸) := hst.mem_pool
          obtain rfl : a = t := by simpa using hmem
          obtain ⟨r', p', T', -, -, hact', -⟩ := hst.acquire_inv
            (ℓ := m) (κ := fun _ => r) (FMap.val_insert_self _ _ _)
          cases hact' with
          | acquire _ cl _ _ _ hfree _ _ =>
            have hfree' : ((tbl2 (W := W) ℓ R m R').lk.insert ℓ (R, .held)).val m =
                some (cl.fml, .free r') := hfree
            rw [FMap.val_insert_of_ne _ hℓm.symm, proof_tbl2_lk_right hℓm] at hfree'
            cases hfree'
      · cases hmv with
        | mk _ hmE hmove _ _ =>
          obtain ⟨-, -, -, -, rfl⟩ := hmE
          cases hmove with
          | node hact' _ =>
            cases hact' with
            | node _ htact =>
              cases htact with
              | acquire _ cl _ _ _ hfree _ _ =>
                have hfree' : ((tbl2 (W := W) ℓ R m R').lk.insert ℓ (R, .held)).val ℓ =
                    some (cl.fml, .free emp) := hfree
                rw [FMap.val_insert_self] at hfree'
                cases hfree'
  -- so the right is, by the clause
  obtain ⟨D', σ', hr, hne, hdead⟩ := h E D q₀ t T none Finset.subset_union_left hStart
    (stopOk_empty _) ⟨_, hfit _⟩ q₀ hleft
  -- the right has no step at `q₀`, and the environment has its move
  have ht₁ : (Cfg.one T t (acquireN m (acquireN ℓ r)) p none : Cfg 𝔸 S W Fml X).pool.val t =
      some (acquireN m (acquireN ℓ r), p) := FMap.val_single_self _ _
  have key : ∀ u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q, (sys M sem E).Reach u u' →
      ((u.2.2.down = false ∧ u.2.1 = Cfg.one T t (acquireN m (acquireN ℓ r)) p none) ∨
        u.2.2.down = true) →
      ((u'.2.2.down = false ∧ u'.2.1 = Cfg.one T t (acquireN m (acquireN ℓ r)) p none) ∨
        u'.2.2.down = true) := by
    intro u u' hreach
    induction hreach with
    | refl => exact id
    | tail _ htr ih =>
      intro h0
      rcases htr with hs | ⟨acc, hmv⟩
      · cases hs with
        | @mk _ σ₁ σ₂ q a B N z hF hst hd =>
          rcases ih h0 with ⟨-, e⟩ | e
          · have e' : σ₁ = Cfg.one T t (acquireN m (acquireN ℓ r)) p none := e
            subst e'
            have hmem : a ∈ ({t} : Finset 𝔸) := hst.mem_pool
            obtain rfl := Finset.mem_singleton.1 hmem
            obtain ⟨r', p', T', -, -, hact', -⟩ := hst.acquire_inv ht₁
            cases hact' with
            | acquire _ cl _ _ _ hfree _ _ =>
              have hfree' : (tbl2 (W := W) ℓ R m R').lk.val m = some (cl.fml, .free r') := hfree
              rw [proof_tbl2_lk_right hℓm] at hfree'
              cases hfree'
          · exact Or.inr e
      · cases hmv with
        | mk _ hmE _ _ _ => exact Or.inr hmE.2.1
  rcases key _ _ hr (Or.inl ⟨rfl, rfl⟩) with ⟨-, e⟩ | e
  · have e' : σ' = Cfg.one T t (acquireN m (acquireN ℓ r)) p none := e
    subst e'
    have htact : TAct sem T g₀ (.acquire ℓ emp) (T.lkIns ℓ (R, .held)) g₁ :=
      TAct.acquire ℓ (halfCell false R) emp rfl (proof_join_cell_cell2 hℓm _ _)
        (proof_tbl2_lk_left ℓ R m R') (proof_join_cell_cell2 hℓm _ _) (join_emp _)
    obtain ⟨z', hz'⟩ := htact.fitsAt_env (σ := Cfg.one T t (acquireN m (acquireN ℓ r)) p none)
      trivial (hfit _)
    exact hdead.2 _ (Or.inr ⟨false, EMove.mk (part := E.part) (q := q₀) (q' := q₁) (D := D')
      (B := ∅) (N := ∅) (hfit _) ⟨rfl, rfl, rfl, rfl, rfl⟩
      (Move.node (EAct.node trivial htact) (Finset.disjoint_empty_left _)) ⟨z', hz'⟩
      (Finset.disjoint_empty_left _)⟩)
  · cases e

end Pool

end SSA
