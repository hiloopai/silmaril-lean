module

public import Silmaril.SSA.Krishnaswami.Thread.PoolClosed3.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolClosed3.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸]

variable [Infinite 𝔸] {S : ActSig.{u}} {W : Type u} [NomSepAlg 𝔸 W] {Fml : Type u}
  [Nominal 𝔸 Fml] {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {t₀ : 𝔸} {g : Part 𝔸 W Fml}
  {D D' : Finset 𝔸} {σs σs' : St 𝔸 S X} {w w' : W} {σ σ' : Cfg 𝔸 S W Fml X}

namespace RunG

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_trans {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {B B' : Finset 𝔸}
    (h : RunG M sem g D σ B D₁ σ₁) (h' : RunG M sem g D₁ σ₁ B' D' σ') :
    RunG M sem g D σ (B ∪ B') D' σ' := by
  induction h with
  | refl => rwa [Finset.empty_union]
  | step hs _ ih =>
    rw [Finset.union_assoc]
    exact RunG.step hs (ih h')

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_subset {B : Finset 𝔸} (h : RunG M sem g D σ B D' σ') : D ⊆ D' := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step hs _ ih =>
    cases hs with
    | mk _ _ _ => exact (Finset.subset_union_left.trans Finset.subset_union_left).trans ih

end RunG

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem DivG.proof_of_runs (I : Finset 𝔸 → Cfg 𝔸 S W Fml X → Prop) (h0 : I D σ)
    (hstep : ∀ D σ, I D σ →
      (∃ t p, σ.pool.val t = some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p)) ∨
        ∃ D₁ σ₁ B D' σ', RunG M sem g D σ ∅ D₁ σ₁ ∧ GStep M sem g D₁ σ₁ B D' σ' ∧ I D' σ') :
    DivG M sem g D σ := by
  refine ⟨fun D σ => ∃ D₁ σ₁ B₁, RunG M sem g D σ B₁ D₁ σ₁ ∧ I D₁ σ₁,
    ⟨D, σ, ∅, RunG.refl D σ, h0⟩, ?_⟩
  rintro D σ ⟨D₁, σ₁, B₁, hr, hI⟩
  cases hr with
  | refl =>
    rcases hstep D σ hI with hb | ⟨D₂, σ₂, B, D', σ', hr, hs, hI'⟩
    · exact Or.inl hb
    · generalize hB : (∅ : Finset 𝔸) = B₀ at hr
      cases hr with
      | refl => exact Or.inr ⟨B, D', σ', hs, D', σ', ∅, RunG.refl _ _, hI'⟩
      | step hs₁ hr₁ =>
        exact Or.inr ⟨_, _, _, hs₁, D', σ', _, hr₁.proof_trans (RunG.single hs), hI'⟩
  | step hs₁ hr₁ => exact Or.inr ⟨_, _, _, hs₁, D₁, σ₁, _, hr₁, hI⟩

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem DivG.proof_step {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {B : Finset 𝔸}
    (hs : GStep M sem g D σ B D₁ σ₁) (h : DivG M sem g D₁ σ₁) : DivG M sem g D σ := by
  obtain ⟨I, hI, hstep⟩ := h
  refine ⟨fun D' σ' => I D' σ' ∨ ∃ B D₁ σ₁, GStep M sem g D' σ' B D₁ σ₁ ∧ I D₁ σ₁,
    Or.inr ⟨B, D₁, σ₁, hs, hI⟩, ?_⟩
  rintro D' σ' (h | ⟨B', D₂, σ₂, hs', hI'⟩)
  · rcases hstep D' σ' h with hb | ⟨B', D₂, σ₂, hs', hI'⟩
    · exact Or.inl hb
    · exact Or.inr ⟨B', D₂, σ₂, hs', Or.inl hI'⟩
  · exact Or.inr ⟨B', D₂, σ₂, hs', Or.inl hI'⟩

namespace Corr

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_tid_inj (hc : Corr t₀ D σs σ) {i j : Thr 𝔸} (hi : i ∈ σs.threads) (hj : j ∈ σs.threads)
    (h : tid t₀ i = tid t₀ j) : i = j := by
  cases i with
  | inl a =>
    cases j with
    | inl b => exact congrArg Sum.inl h
    | inr v =>
      have ha : a = t₀ := h
      exact (hc.fresh (ha ▸ St.inl_mem_threads.1 hi)).elim
  | inr u =>
    cases j with
    | inl b =>
      have hb : t₀ = b := h
      exact (hc.fresh (hb ▸ St.inl_mem_threads.1 hj)).elim
    | inr v => rfl

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_main_not_th (hc : Corr t₀ D σs σ) : σ.th.val t₀ = none := by
  refine FMap.not_mem_dom_iff.1 fun h => ?_
  have hm := (hc.th t₀).2 h
  unfold St.mode at hm
  cases e : σs.thr.val t₀ with
  | none => rw [e] at hm; cases hm
  | some p => exact hc.fresh (FMap.mem_dom_of_eq_some e)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_of_pool (hc : Corr t₀ D σs σ) {t : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p)) :
    ∃ i ∈ σs.threads, tid t₀ i = t ∧ σs.tree i = some (Tree.forget c) := by
  obtain ⟨i, hi, rfl⟩ := hc.pool t (FMap.mem_dom_of_eq_some ht)
  obtain ⟨tr, htr⟩ := St.mem_threads.1 hi
  rcases hc.tree i tr htr with ⟨c₁, p₁, h1, rfl⟩ | ⟨h1, -⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h1.symm.trans ht))
    exact ⟨i, hi, rfl, htr⟩
  · exact (h1 (FMap.mem_dom_of_eq_some ht)).elim

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_of_tree (hc : Corr t₀ D σs σ) {i : Thr 𝔸} {tr : Tree (thrSig 𝔸 S).R X}
    (htr : σs.tree i = some tr) (hne : ¬ Ended tr) :
    ∃ c p, σ.pool.val (tid t₀ i) = some (c, p) ∧ tr = Tree.forget c := by
  rcases hc.tree i tr htr with h | ⟨-, ⟨-, κ, rfl⟩ | ⟨x, p, -, rfl⟩⟩
  · exact h
  · exact (hne (ended_stop κ)).elim
  · exact (hne (ended_ret x)).elim

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_mono (hc : Corr t₀ D σs σ) (hD : D ⊆ D') : Corr t₀ D' σs σ where
  main := hD hc.main
  fresh := hc.fresh
  thrD := hc.thrD.trans hD
  lkD := hc.lkD.trans hD
  sup i tr htr := supports_mono hD (hc.sup i tr htr)
  tree := hc.tree
  pool := hc.pool
  out := hc.out
  th := hc.th
  run := hc.run
  lk := hc.lk

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_setThr (hc : Corr t₀ D σs σ) {i : Thr 𝔸} (hi : i ∈ σs.threads)
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val (tid t₀ i) = some (c, p)) (c' : Tree (thrSigF 𝔸 Fml S).R X)
    (p' : Part 𝔸 W Fml) (hsup : Supports (↑D : Set 𝔸) c') :
    Corr t₀ D (σs.setTree i (Tree.forget c')) (σ.setThr (tid t₀ i) c' p') := by
  have hdom : (σ.setThr (tid t₀ i) c' p').pool.dom = σ.pool.dom := by
    show (σ.pool.insert _ _).dom = _
    rw [FMap.dom_insert]
    exact Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some ht)
  refine
    { main := hc.main
      fresh := by rw [St.thr_dom_setTree]; exact hc.fresh
      thrD := by rw [St.thr_dom_setTree]; exact hc.thrD
      lkD := by rw [St.lk_setTree]; exact hc.lkD
      sup := fun j tr hj => ?_
      tree := fun j tr hj => ?_
      pool := fun a ha => ?_
      out := hc.out
      th := fun a => by rw [St.mode_setTree]; exact hc.th a
      run := fun a Q e h => by rw [hdom]; exact hc.run a Q e h
      lk := fun ℓ => by rw [St.lk_setTree]; exact hc.lk ℓ }
  · by_cases hji : j = i
    · subst hji
      rw [St.tree_setTree_self hi ⟨D, Tree.forget_supports hsup⟩] at hj
      obtain rfl := Option.some.inj hj
      exact Tree.forget_supports hsup
    · rw [St.tree_setTree_of_ne hji] at hj
      exact hc.sup j tr hj
  · by_cases hji : j = i
    · subst hji
      rw [St.tree_setTree_self hi ⟨D, Tree.forget_supports hsup⟩] at hj
      obtain rfl := Option.some.inj hj
      exact Or.inl ⟨c', p', FMap.val_insert_self _ _ _, rfl⟩
    · rw [St.tree_setTree_of_ne hji] at hj
      have hjt : j ∈ σs.threads := St.mem_threads.2 ⟨tr, hj⟩
      have hne : tid t₀ j ≠ tid t₀ i := fun e => hji (hc.proof_tid_inj hjt hi e)
      rcases hc.tree j tr hj with ⟨c₁, p₁, h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c₁, p₁, (FMap.val_insert_of_ne _ hne _).trans h1, h2⟩
      · exact Or.inr ⟨by rw [hdom]; exact h1, h2⟩
  · rw [hdom] at ha
    rw [St.threads_setTree]
    exact hc.pool a ha

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem proof_addThr (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∉ σs.thr.dom) (hat : a ≠ t₀)
    (haD : a ∈ D) (c₂ : Tree (thrSigF 𝔸 Fml S).R X) (pc : Part 𝔸 W Fml) (Q : Fml)
    (hsup : Supports (↑D : Set 𝔸) c₂) :
    Corr t₀ D (σs.addThr a (Tree.forget c₂))
      ((σ.setThr a c₂ pc).withTbl (σ.toTbl.thIns a (Q, .running))) := by
  have hne : ∀ j, j ∈ σs.threads → tid t₀ j ≠ a := by
    intro j hj e
    cases j with
    | inl b =>
      have hb : b = a := e
      exact ha (hb ▸ St.inl_mem_threads.1 hj)
    | inr u => exact hat (Eq.symm e)
  refine
    { main := hc.main
      fresh := by
        rw [St.thr_dom_addThr]
        exact fun h => (Finset.mem_insert.1 h).elim (fun e => hat e.symm) hc.fresh
      thrD := by
        rw [St.thr_dom_addThr]
        exact Finset.insert_subset haD hc.thrD
      lkD := hc.lkD
      sup := fun j tr hj => ?_
      tree := fun j tr hj => ?_
      pool := fun b hb => ?_
      out := hc.out
      th := fun b => ?_
      run := fun b Q' e h => ?_
      lk := hc.lk }
  · by_cases hja : j = Sum.inl a
    · subst hja
      rw [St.tree_addThr_self _ _ ⟨D, Tree.forget_supports hsup⟩] at hj
      obtain rfl := Option.some.inj hj
      exact Tree.forget_supports hsup
    · rw [St.tree_addThr_of_ne hja] at hj
      exact hc.sup j tr hj
  · by_cases hja : j = Sum.inl a
    · subst hja
      rw [St.tree_addThr_self _ _ ⟨D, Tree.forget_supports hsup⟩] at hj
      obtain rfl := Option.some.inj hj
      exact Or.inl ⟨c₂, pc, FMap.val_insert_self _ _ _, rfl⟩
    · rw [St.tree_addThr_of_ne hja] at hj
      have hjt : j ∈ σs.threads := St.mem_threads.2 ⟨tr, hj⟩
      have hne' := hne j hjt
      rcases hc.tree j tr hj with ⟨c₁, p₁, h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c₁, p₁, (FMap.val_insert_of_ne _ hne' _).trans h1, h2⟩
      · refine Or.inr ⟨fun h => ?_, h2⟩
        have h' : tid t₀ j ∈ (σ.pool.insert a (c₂, pc)).dom := h
        rw [FMap.dom_insert] at h'
        exact (Finset.mem_insert.1 h').elim hne' h1
  · have hb' : b ∈ (σ.pool.insert a (c₂, pc)).dom := hb
    rw [FMap.dom_insert] at hb'
    rw [St.threads_addThr]
    rcases Finset.mem_insert.1 hb' with rfl | hb'
    · exact ⟨Sum.inl b, Finset.mem_insert_self _ _, rfl⟩
    · obtain ⟨i, hi, e⟩ := hc.pool b hb'
      exact ⟨i, Finset.mem_insert_of_mem hi, e⟩
  · show _ ↔ b ∈ (σ.th.insert a (Q, ThrE.running)).dom
    rw [FMap.dom_insert]
    by_cases hba : b = a
    · subst hba
      rw [St.mode_addThr_self]
      exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => rfl⟩
    · rw [St.mode_addThr_of_ne hba, hc.th b]
      exact ⟨Finset.mem_insert_of_mem, fun h => (Finset.mem_insert.1 h).elim (fun e => (hba e).elim) id⟩
  · have h' : (σ.th.insert a (Q, ThrE.running)).val b = some (Q', e) := h
    show e = ThrE.running ↔ b ∈ (σ.pool.insert a (c₂, pc)).dom
    rw [FMap.dom_insert]
    by_cases hba : b = a
    · subst hba
      rw [FMap.val_insert_self] at h'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h')
      exact ⟨fun _ => Finset.mem_insert_self _ _, fun _ => rfl⟩
    · rw [FMap.val_insert_of_ne _ hba] at h'
      rw [hc.run b Q' e h']
      exact ⟨Finset.mem_insert_of_mem, fun h => (Finset.mem_insert.1 h).elim (fun e => (hba e).elim) id⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropThr (hc : Corr t₀ D σs σ) {a : 𝔸} {Q : Fml} {pq : Part 𝔸 W Fml}
    (hth : σ.th.val a = some (Q, .stopped pq)) :
    Corr t₀ D (σs.dropThr a) (σ.withTbl (σ.toTbl.thDel a)) := by
  have hap : a ∉ σ.pool.dom := fun h => by
    have := (hc.run a Q _ hth).2 h
    cases this
  refine
    { main := hc.main
      fresh := fun h => hc.fresh (Finset.mem_of_mem_erase (by rwa [St.thr_dom_dropThr] at h))
      thrD := by
        rw [St.thr_dom_dropThr]
        exact (Finset.erase_subset _ _).trans hc.thrD
      lkD := hc.lkD
      sup := fun j tr hj => ?_
      tree := fun j tr hj => ?_
      pool := fun b hb => ?_
      out := hc.out
      th := fun b => ?_
      run := fun b Q' e h => ?_
      lk := hc.lk }
  · by_cases hja : j = Sum.inl a
    · subst hja
      rw [St.tree_dropThr_self] at hj
      cases hj
    · rw [St.tree_dropThr_of_ne hja] at hj
      exact hc.sup j tr hj
  · by_cases hja : j = Sum.inl a
    · subst hja
      rw [St.tree_dropThr_self] at hj
      cases hj
    · rw [St.tree_dropThr_of_ne hja] at hj
      exact hc.tree j tr hj
  · obtain ⟨i, hi, e⟩ := hc.pool b hb
    refine ⟨i, ?_, e⟩
    rw [St.threads_dropThr]
    refine Finset.mem_erase.2 ⟨fun hia => ?_, hi⟩
    subst hia
    have hba : a = b := e
    exact hap (hba ▸ hb)
  · show _ ↔ b ∈ (σ.th.erase a).dom
    rw [FMap.dom_erase]
    by_cases hba : b = a
    · subst hba
      rw [St.mode_dropThr_self]
      exact ⟨fun h => (nomatch h), fun h => (Finset.notMem_erase _ _ h).elim⟩
    · rw [St.mode_dropThr_of_ne hba, hc.th b]
      exact ⟨fun h => Finset.mem_erase.2 ⟨hba, h⟩, Finset.mem_of_mem_erase⟩
  · have h' : (σ.th.erase a).val b = some (Q', e) := h
    by_cases hba : b = a
    · subst hba
      rw [FMap.val_erase_self] at h'
      cases h'
    · rw [FMap.val_erase_of_ne _ hba] at h'
      exact hc.run b Q' e h'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_detach (hc : Corr t₀ D σs σ) {a : 𝔸} (ha : a ∈ σ.th.dom) :
    Corr t₀ D (σs.detach a) (σ.withTbl (σ.toTbl.thDel a)) := by
  have hat : a ∈ σs.thr.dom := by
    have hm := (hc.th a).2 ha
    unfold St.mode at hm
    cases e : σs.thr.val a with
    | none => rw [e] at hm; cases hm
    | some p => exact FMap.mem_dom_of_eq_some e
  refine
    { main := hc.main
      fresh := by rw [St.thr_dom_detach]; exact hc.fresh
      thrD := by rw [St.thr_dom_detach]; exact hc.thrD
      lkD := by rw [St.lk_detach]; exact hc.lkD
      sup := fun j tr hj => by rw [St.tree_detach] at hj; exact hc.sup j tr hj
      tree := fun j tr hj => by rw [St.tree_detach] at hj; exact hc.tree j tr hj
      pool := fun b hb => by rw [St.threads_detach]; exact hc.pool b hb
      out := hc.out
      th := fun b => ?_
      run := fun b Q' e h => ?_
      lk := fun ℓ => by rw [St.lk_detach]; exact hc.lk ℓ }
  · show _ ↔ b ∈ (σ.th.erase a).dom
    rw [FMap.dom_erase]
    by_cases hba : b = a
    · subst hba
      rw [St.mode_detach_self hat]
      exact ⟨fun h => (nomatch h), fun h => (Finset.notMem_erase _ _ h).elim⟩
    · rw [St.mode_detach_of_ne hba, hc.th b]
      exact ⟨fun h => Finset.mem_erase.2 ⟨hba, h⟩, Finset.mem_of_mem_erase⟩
  · have h' : (σ.th.erase a).val b = some (Q', e) := h
    by_cases hba : b = a
    · subst hba
      rw [FMap.val_erase_self] at h'
      cases h'
    · rw [FMap.val_erase_of_ne _ hba] at h'
      exact hc.run b Q' e h'

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_setLock (hc : Corr t₀ D σs σ) {ℓ : 𝔸} (hl : ℓ ∈ D) (R : Fml)
    (e : LockE (Part 𝔸 W Fml)) :
    Corr t₀ D (σs.setLock ℓ e.st) (σ.withTbl (σ.toTbl.lkIns ℓ (R, e))) :=
  { main := hc.main
    fresh := hc.fresh
    thrD := hc.thrD
    lkD := by
      rw [St.lk_setLock, FMap.dom_insert]
      exact Finset.insert_subset hl hc.lkD
    sup := hc.sup
    tree := hc.tree
    pool := hc.pool
    out := hc.out
    th := hc.th
    run := hc.run
    lk := fun ℓ' => by
      show (σs.lk.insert ℓ e.st).val ℓ' = ((σ.lk.insert ℓ (R, e)).val ℓ').map _
      by_cases h : ℓ' = ℓ
      · subst h
        rw [FMap.val_insert_self, FMap.val_insert_self]
        rfl
      · rw [FMap.val_insert_of_ne _ h, FMap.val_insert_of_ne _ h]
        exact hc.lk ℓ' }

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_dropLock (hc : Corr t₀ D σs σ) (ℓ : 𝔸) :
    Corr t₀ D (σs.dropLock ℓ) (σ.withTbl (σ.toTbl.lkDel ℓ)) :=
  { main := hc.main
    fresh := hc.fresh
    thrD := hc.thrD
    lkD := by
      rw [St.lk_dropLock, FMap.dom_erase]
      exact (Finset.erase_subset _ _).trans hc.lkD
    sup := hc.sup
    tree := hc.tree
    pool := hc.pool
    out := hc.out
    th := hc.th
    run := hc.run
    lk := fun ℓ' => by
      show (σs.lk.erase ℓ).val ℓ' = ((σ.lk.erase ℓ).val ℓ').map _
      by_cases h : ℓ' = ℓ
      · subst h
        rw [FMap.val_erase_self, FMap.val_erase_self]
        rfl
      · rw [FMap.val_erase_of_ne _ h, FMap.val_erase_of_ne _ h]
        exact hc.lk ℓ' }

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_leave (hc : Corr t₀ D σs σ) {a : 𝔸} {p : Part 𝔸 W Fml}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .stop, PUnit.unit⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    (ht : σ.pool.val a = some (Tree.node ⟨.inr .stop, PUnit.unit⟩ κ, p)) (hao : a ∉ σ.out.dom)
    {τ : Cfg 𝔸 S W Fml X} (hpool : τ.pool = σ.pool.erase a) (hout : τ.out = σ.out)
    (hlk : τ.lk = σ.lk) (hdom : τ.th.dom = σ.th.dom)
    (hrun : ∀ b Q e, τ.th.val b = some (Q, e) →
      (b ≠ a ∧ σ.th.val b = some (Q, e)) ∨ (b = a ∧ e ≠ ThrE.running)) :
    Corr t₀ D σs τ := by
  refine
    { main := hc.main
      fresh := hc.fresh
      thrD := hc.thrD
      lkD := hc.lkD
      sup := hc.sup
      tree := fun j tr hj => ?_
      pool := fun b hb => ?_
      out := fun b hb => hc.out b (by rwa [hout] at hb)
      th := fun b => by rw [hdom]; exact hc.th b
      run := fun b Q e h => ?_
      lk := fun ℓ => by rw [hlk]; exact hc.lk ℓ }
  · rw [hpool, hout, FMap.dom_erase]
    by_cases hja : tid t₀ j = a
    · rcases hc.tree j tr hj with ⟨c₁, p₁, h1, rfl⟩ | ⟨h1, -⟩
      · rw [hja, ht] at h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        refine Or.inr ⟨by rw [hja]; exact Finset.notMem_erase _ _,
          Or.inl ⟨by rw [hja]; exact hao, fun r => Tree.forget (κ r), ?_⟩⟩
        exact Tree.forget_node (.inr .stop) PUnit.unit κ
      · exact (h1 (hja ▸ FMap.mem_dom_of_eq_some ht)).elim
    · rcases hc.tree j tr hj with ⟨c₁, p₁, h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨c₁, p₁, (FMap.val_erase_of_ne _ hja).trans h1, h2⟩
      · exact Or.inr ⟨fun h => h1 (Finset.mem_of_mem_erase h), h2⟩
  · rw [hpool, FMap.dom_erase] at hb
    exact hc.pool b (Finset.mem_of_mem_erase hb)
  · rw [hpool, FMap.dom_erase]
    rcases hrun b Q e h with ⟨hba, h'⟩ | ⟨rfl, hne⟩
    · rw [hc.run b Q e h']
      exact ⟨fun h => Finset.mem_erase.2 ⟨hba, h⟩, Finset.mem_of_mem_erase⟩
    · exact ⟨fun h => (hne h).elim, fun h => (Finset.notMem_erase _ _ h).elim⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_ret (hc : Corr t₀ D σs σ) {x : X} {p : Part 𝔸 W Fml}
    (ht : σ.pool.val t₀ = some (Tree.ret x, p)) :
    Corr t₀ D σs ((σ.dropThr t₀).putOut t₀ x p) := by
  refine
    { main := hc.main
      fresh := hc.fresh
      thrD := hc.thrD
      lkD := hc.lkD
      sup := hc.sup
      tree := fun j tr hj => ?_
      pool := fun b hb => ?_
      out := fun b hb => ?_
      th := hc.th
      run := fun b Q e h => ?_
      lk := hc.lk }
  · show (∃ c p', (σ.pool.erase t₀).val (tid t₀ j) = some (c, p') ∧ tr = Tree.forget c) ∨
      (tid t₀ j ∉ (σ.pool.erase t₀).dom ∧
        ((tid t₀ j ∉ (σ.out.insert t₀ (x, p)).dom ∧ _) ∨
          ∃ x' p', (σ.out.insert t₀ (x, p)).val (tid t₀ j) = some (x', p') ∧ _))
    rw [FMap.dom_erase, FMap.dom_insert]
    by_cases hja : tid t₀ j = t₀
    · rcases hc.tree j tr hj with ⟨c₁, p₁, h1, rfl⟩ | ⟨h1, -⟩
      · rw [hja, ht] at h1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
        exact Or.inr ⟨by rw [hja]; exact Finset.notMem_erase _ _,
          Or.inr ⟨x, p, by rw [hja]; exact FMap.val_insert_self _ _ _, Tree.forget_ret x⟩⟩
      · exact (h1 (by rw [hja]; exact FMap.mem_dom_of_eq_some ht)).elim
    · rcases hc.tree j tr hj with ⟨c₁, p₁, h1, h2⟩ | ⟨h1, ⟨h2, h3⟩ | ⟨x', p', h2, h3⟩⟩
      · exact Or.inl ⟨c₁, p₁, (FMap.val_erase_of_ne _ hja).trans h1, h2⟩
      · exact Or.inr ⟨fun h => h1 (Finset.mem_of_mem_erase h),
          Or.inl ⟨fun h => (Finset.mem_insert.1 h).elim hja h2, h3⟩⟩
      · exact Or.inr ⟨fun h => h1 (Finset.mem_of_mem_erase h),
          Or.inr ⟨x', p', (FMap.val_insert_of_ne _ hja _).trans h2, h3⟩⟩
  · have hb' : b ∈ (σ.pool.erase t₀).dom := hb
    rw [FMap.dom_erase] at hb'
    exact hc.pool b (Finset.mem_of_mem_erase hb')
  · have hb' : b ∈ (σ.out.insert t₀ (x, p)).dom := hb
    rw [FMap.dom_insert] at hb'
    exact (Finset.mem_insert.1 hb').elim id (hc.out b)
  · have h' : σ.th.val b = some (Q, e) := h
    show e = ThrE.running ↔ b ∈ (σ.pool.erase t₀).dom
    rw [FMap.dom_erase, hc.run b Q e h']
    have hb : b ≠ t₀ := fun hb => by
      rw [hb, hc.proof_main_not_th] at h'
      cases h'
    exact ⟨fun h => Finset.mem_erase.2 ⟨hb, h⟩, Finset.mem_of_mem_erase⟩

end Corr

end Pool

end SSA
