module

public import Silmaril.SSA.CASWorldBridge.Defs

public section
namespace SSA.CASWorldBridge.Proofs

open Nom SepAlg RAV Pool
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {W B F X : Type} [NomSepAlg A W] [NomSepAlg A B] [Nominal A F] [Nominal A X]
  {M : Machine A S W} {R : Over M B}
  {sem : F → Set (Part A W F)} {t : A} {g : Part A W F} {D E : Finset A}
  {s : St A S X} {V : Views A} {m : B} {σ : Cfg A S W F X} {τ : Tok A F}

omit [Infinite A] in
private theorem tid_map (π : FinPerm A) (t : A) (i : Thr A) :
    tid (π t) (π • i) = π (tid t i) := by
  cases i <;> rfl

omit [Infinite A] in
private theorem untid_map (π : FinPerm A) (t a : A) :
    untid (π t) (π a) = π • untid t a := by
  by_cases ha : a = t
  · subst a
    rw [untid_self, untid_self]
    rfl
  · rw [untid_of_ne (π.toPerm.injective.ne ha), untid_of_ne ha]
    rfl

omit [Infinite A] in
private theorem corr_map (π : FinPerm A) (h : Corr t D s σ) :
    Corr (π t) (D.map π.toEmbedding) (π • s) (π • σ) := by
  constructor
  · exact Finset.mem_map.mpr ⟨t, h.main, rfl⟩
  · simpa only [St.smul_thr, FMap.mem_smul_dom] using h.fresh
  · rw [St.smul_thr, FMap.smul_dom, Finset.map_subset_map]
    exact h.thrD
  · rw [St.smul_lk, FMap.smul_dom, Finset.map_subset_map]
    exact h.lkD
  · intro i tr he
    obtain ⟨i, rfl⟩ := MulAction.surjective π i
    rw [St.smul_tree] at he
    obtain ⟨tr, ht, rfl⟩ := Option.map_eq_some_iff.mp he
    exact supports_map_smul π (h.sup _ _ ht)
  · intro i tr he
    obtain ⟨i, rfl⟩ := MulAction.surjective π i
    rw [St.smul_tree] at he
    obtain ⟨tr, ht, rfl⟩ := Option.map_eq_some_iff.mp he
    rw [tid_map, Cfg.smul_pool, Cfg.smul_out]
    rcases h.tree _ _ ht with ⟨c, p, ep, rfl⟩ | ⟨hn, ho⟩
    · exact Or.inl ⟨π • c, π • p, FMap.smul_val_of_some π ep, Tree.smul_forget π c⟩
    refine Or.inr ⟨mt FMap.mem_smul_dom.mp hn, ?_⟩
    rcases ho with ⟨ho, κ, rfl⟩ | ⟨x, q, hx, rfl⟩
    · have he' := St.tree_smul_node ht π
      rw [St.smul_tree, ht] at he'
      exact Or.inl ⟨mt FMap.mem_smul_dom.mp ho, _, Option.some.inj he'⟩
    · exact Or.inr ⟨π • x, π • q, FMap.smul_val_of_some π hx, Tree.smul_ret π x⟩
  · intro a ha
    obtain ⟨a, rfl⟩ := π.toPerm.surjective a
    obtain ⟨i, hi, eq⟩ := h.pool a (FMap.mem_smul_dom.mp ha)
    exact ⟨π • i, St.mem_smul_threads.mpr (by rwa [inv_smul_smul]), by rw [tid_map, eq]⟩
  · intro a ha
    obtain ⟨a, rfl⟩ := π.toPerm.surjective a
    exact congrArg π.toPerm (h.out a (FMap.mem_smul_dom.mp ha))
  · intro a
    obtain ⟨a, rfl⟩ := π.toPerm.surjective a
    rw [St.smul_mode, Cfg.smul_toTbl, Tbl.smul_th, FMap.mem_smul_dom]
    exact h.th a
  · intro a q e he
    obtain ⟨a, rfl⟩ := π.toPerm.surjective a
    rw [Cfg.smul_pool, FMap.mem_smul_dom]
    have he' := FMap.val_of_smul_val (π := π) (m := σ.th) he
    rw [FinPerm.inv_apply_self] at he'
    have hr := h.run a (π⁻¹ • q) (π⁻¹ • e) he'
    cases e <;> simpa using hr
  · intro l
    obtain ⟨l, rfl⟩ := π.toPerm.surjective l
    rw [St.smul_lk_val, h.lk, Cfg.smul_toTbl, Tbl.smul_lk, FMap.smul_val_apply]
    cases σ.lk.val l with
    | none => rfl
    | some ent => obtain ⟨_, st⟩ := ent; cases st <;> rfl

private theorem cur_map (π : FinPerm A) {U : RA.View A} {q : W} (h : R.CurAt U q m) :
    R.CurAt (π • U) (π • q) (π • m) := by
  obtain ⟨n, ⟨r, hr⟩, rfl, hu⟩ := h
  exact ⟨π • n, ⟨π • r, NomSepAlg.join_smul π hr⟩, R.erase_smul π n, R.cur_smul hu π⟩

private theorem all_map (π : FinPerm A) (h : CurAll R t V σ m) :
    CurAll R (π t) (π • V) (π • σ) (π • m) := by
  constructor
  · intro a c p he
    have he' := FMap.val_of_smul_val (π := π) (m := σ.pool) he
    have hh := cur_map π (h.thr _ (π⁻¹ • c) (π⁻¹ • p) he')
    rw [Views.smul_view, ← untid_map, FinPerm.apply_inv_self] at hh
    simpa only [Prod.smul_fst, smul_inv_smul] using hh
  · intro l q p he
    have he' := FMap.val_of_smul_val (π := π) (m := σ.lk) he
    have hh := cur_map π (h.lock _ (π⁻¹ • q) (π⁻¹ • p) he')
    rw [Views.smul_lock, FinPerm.apply_inv_self] at hh
    simpa only [Prod.smul_fst, smul_inv_smul] using hh
  · intro a q p he
    have he' := FMap.val_of_smul_val (π := π) (m := σ.th) he
    have hh := cur_map π (h.ent _ (π⁻¹ • q) (π⁻¹ • p) he')
    rw [Views.smul_view, ← untid_map, FinPerm.apply_inv_self] at hh
    simpa only [Prod.smul_fst, smul_inv_smul] using hh

private theorem map_posts (R : Over M B)
    (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (π : FinPerm A) {Q Q' : A → Finset A → Set (X × Part A W F)}
    (hq : ∀ a H y, y ∈ Q a H → π • y ∈ Q' (π a) (H.map π.toEmbedding))
    (h : GoodQRev M sem Q D σ g) :
    GoodQRev M sem Q' (D.map π.toEmbedding) (π • σ) (π • g) := by
  refine ⟨h.fits.smul hs π, ?_⟩
  intro a c p he
  obtain ⟨a, rfl⟩ := π.toPerm.surjective a
  rw [Cfg.smul_pool, FMap.smul_val_apply] at he
  obtain ⟨⟨c', p'⟩, old, eq⟩ := Option.map_eq_some_iff.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  refine (h.safe a c' p' old).smul R.sc_equivariant hs π (hq a) ?_
  rintro _ y ⟨r, hr, hy⟩
  exact ⟨π • r, FMap.smul_val_of_some π hr, hs π r y hy⟩

/-- Equivariance of the old invariant, including the run-token bound. -/
theorem rename (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (π : FinPerm A) (h : RInv R sem t g D (s, V) m σ) :
    RInv R sem (π t) (π • g) (D.map π.toEmbedding) (π • s, π • V) (π • m) (π • σ) := by
  obtain ⟨τ, hf⟩ := h.rel.whole
  have hf' : FitsAt sem (π • σ) (π • g) (R.erase (π • m), π • τ) := by
    rw [R.erase_smul]
    exact hf.smul hs π
  have hg := map_posts R hs π (Q' := mainPost (π t))
    (fun a _ _ (eq : a = t) => congrArg π.toPerm eq) h.rel.good
  refine ⟨⟨corr_map π h.rel.corr, ⟨_, hf'⟩, hg.safe, ?_⟩, all_map π h.cur⟩
  intro τ' hf''
  obtain rfl := (Prod.mk.inj (hf''.prod.func hf'.prod)).2
  change (π • τ.2.2).dom ⊆ _
  rw [FMap.smul_dom, Finset.map_subset_map]
  exact h.rel.runs τ hf

/-- Rename only invisible names. Actual scheduler allocations need not
avoid stale names known just to the proof. -/
theorem freshen {Q : Set (X × Part A W F)} {G : B}
    (hs : ∀ (π : FinPerm A) q p, p ∈ sem q → π • p ∈ sem (π • q))
    (hq : ∀ (π : FinPerm A) y, y ∈ Q → π • y ∈ Q)
    (h : Framed R sem Q G t D (s, V) m σ τ) {U : Finset A}
    (hu : Disjoint U (supp s ∪ supp V ∪ supp m)) :
    ∃ t' D' σ' τ', Framed R sem Q G t' D' (s, V) m σ' τ' ∧ Disjoint U D' := by
  let Z : Finset A := supp s ∪ supp V ∪ supp m
  obtain ⟨π, fix, apart⟩ := exists_fresh_swap (D \ Z) (U ∪ Z)
  have fixed : ∀ a ∈ Z, π a = a := fun a ha =>
    fix a (fun hb => (Finset.mem_sdiff.mp hb).2 ha)
      (fun hb => Finset.disjoint_left.mp apart hb (Finset.mem_union_right U ha))
  have disj : Disjoint U (D.map π.toEmbedding) := by
    apply Finset.disjoint_right.mpr
    intro a ha hb
    obtain ⟨b, hD, rfl⟩ := Finset.mem_map.mp ha
    change π b ∈ U at hb
    by_cases hz : b ∈ Z
    · rw [fixed b hz] at hb
      exact Finset.disjoint_left.mp hu hb hz
    · have moved : π b ∈ (D \ Z).map π.toEmbedding :=
        Finset.mem_map.mpr ⟨b, Finset.mem_sdiff.mpr ⟨hD, hz⟩, rfl⟩
      exact Finset.disjoint_left.mp apart moved (Finset.mem_union_left Z hb)
  have es : π • s = s := smul_eq_of_fixes_supp fun a ha => fixed a (by simp [Z, ha])
  have ev : π • V = V := smul_eq_of_fixes_supp fun a ha => fixed a (by simp [Z, ha])
  have em : π • m = m := smul_eq_of_fixes_supp fun a ha => fixed a (by simp [Z, ha])
  have eg : π • G = G := by
    obtain ⟨r, hr⟩ := h.frame
    apply smul_eq_of_fixes_supp
    intro a ha
    exact fixed a (Finset.mem_union_right _ (by rw [R.w1 _ _ _ hr]; exact Finset.mem_union_right _ ha))
  have env : π • ((R.erase G, emp) : Part A W F) = (R.erase G, emp) :=
    Prod.ext ((R.erase_smul π G).symm.trans (congrArg R.erase eg)) (NomSepAlg.smul_emp π)
  have inv := rename hs π h.inv
  rw [env, es, ev, em] at inv
  have post := map_posts R hs π (Q' := fun _ _ => Q) (fun _ _ => hq π) h.post
  rw [env] at post
  have fits := h.fits.smul hs π
  rw [env] at fits
  change FitsAt sem _ _ (π • R.erase m, π • τ) at fits
  rw [← R.erase_smul, em] at fits
  exact ⟨_, _, _, _, ⟨inv, fits, post, FMap.mem_smul_dom.mpr h.main,
    mt FMap.mem_smul_dom.mp h.noRun, h.frame⟩, disj⟩

end SSA.CASWorldBridge.Proofs
