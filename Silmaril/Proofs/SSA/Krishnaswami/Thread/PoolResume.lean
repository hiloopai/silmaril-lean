module

public import Silmaril.SSA.Krishnaswami.Thread.PoolResume.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolResume.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

section Unret

variable {X : Type u}

namespace Unret

variable {P : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X}

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_ret (h : Unret P σ τ) {s : 𝔸} {x : X} {p : Part 𝔸 W Fml}
    (hs : σ.pool.val s = some (Tree.ret x, p)) (hsP : s ∉ P) (ho : σ.out.val s = none) :
    Unret (insert s P) ((σ.dropThr s).putOut s x p) τ where
  tbl := h.tbl
  rest := h.rest
  tok := h.tok
  same a ha := by
    have has : a ≠ s := fun e => ha (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨h1, h2⟩ := h.same a fun hm => ha (Finset.mem_insert_of_mem hm)
    exact ⟨by simpa [Cfg.dropThr, Cfg.putOut, has] using h1,
      by simpa [Cfg.dropThr, Cfg.putOut, has] using h2⟩
  pend a ha := by
    rcases Finset.mem_insert.1 ha with rfl | haP
    · exact ⟨x, p, by simp [Cfg.putOut], by simp [Cfg.dropThr, Cfg.putOut],
        (h.same a hsP).1.trans hs, (h.same a hsP).2.trans ho⟩
    · have has : a ≠ s := fun e => hsP (e ▸ haP)
      obtain ⟨x', p', h1, h2, h3, h4⟩ := h.pend a haP
      exact ⟨x', p', by simpa [Cfg.dropThr, Cfg.putOut, has] using h1,
        by simpa [Cfg.dropThr, Cfg.putOut, has] using h2, h3, h4⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_resume (h : Unret P σ τ) {s : 𝔸} (hs : s ∈ P) :
    Unret (P.erase s) ((σ.dropOut s).dropTok s) ((τ.dropThr s).dropTok s) where
  tbl := h.tbl
  rest := h.rest
  tok := by
    show τ.tok.erase s = σ.tok.erase s
    rw [h.tok]
  same a ha := by
    by_cases has : a = s
    · subst has
      obtain ⟨x, p, -, h2, -, h4⟩ := h.pend a hs
      exact ⟨by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut] using h2.symm,
        by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut] using h4⟩
    · obtain ⟨h1, h2⟩ := h.same a fun hm => ha (Finset.mem_erase.2 ⟨has, hm⟩)
      exact ⟨by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut, has] using h1,
        by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut, has] using h2⟩
  pend a ha := by
    obtain ⟨has, haP⟩ := Finset.mem_erase.1 ha
    obtain ⟨x', p', h1, h2, h3, h4⟩ := h.pend a haP
    exact ⟨x', p', by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut, has] using h1,
      by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut, has] using h2,
      by simpa [Cfg.dropThr, Cfg.dropTok, Cfg.dropOut, has] using h3, h4⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_carries (P : Finset 𝔸) :
    Carries (Unret (S := S) (W := W) (Fml := Fml) (X := X) P) (fun s => s ∉ P) where
  tbl := fun T h => ⟨rfl, h.rest, h.tok, h.same, h.pend⟩
  setTok := fun {σ τ s} Q h _ => ⟨h.tbl, h.rest, by
      show τ.tok.insert s Q = σ.tok.insert s Q
      rw [h.tok], h.same, h.pend⟩
  dropTok := fun {σ τ s} h _ => ⟨h.tbl, h.rest, by
      show τ.tok.erase s = σ.tok.erase s
      rw [h.tok], h.same, h.pend⟩
  setThr := fun {σ τ s} c p h hok => ⟨h.tbl, h.rest, h.tok, fun a ha => by
      by_cases has : a = s
      · subst has
        exact ⟨by simp [Cfg.setThr], (h.same a ha).2⟩
      · exact ⟨by simpa [Cfg.setThr, has] using (h.same a ha).1, (h.same a ha).2⟩,
    fun a ha => by
      have has : a ≠ s := fun e => hok (e ▸ ha)
      obtain ⟨x, q, h1, h2, h3, h4⟩ := h.pend a ha
      exact ⟨x, q, h1, by simpa [Cfg.setThr, has] using h2,
        by simpa [Cfg.setThr, has] using h3, h4⟩⟩
  dropThr := fun {σ τ s} h hok => ⟨h.tbl, h.rest, h.tok, fun a ha => by
      by_cases has : a = s
      · subst has
        exact ⟨by simp [Cfg.dropThr], (h.same a ha).2⟩
      · exact ⟨by simpa [Cfg.dropThr, has] using (h.same a ha).1, (h.same a ha).2⟩,
    fun a ha => by
      have has : a ≠ s := fun e => hok (e ▸ ha)
      obtain ⟨x, q, h1, h2, h3, h4⟩ := h.pend a ha
      exact ⟨x, q, h1, by simpa [Cfg.dropThr, has] using h2,
        by simpa [Cfg.dropThr, has] using h3, h4⟩⟩
  putOut := fun {σ τ s} x p h hok => ⟨h.tbl, h.rest, h.tok, fun a ha => by
      by_cases has : a = s
      · subst has
        exact ⟨(h.same a ha).1, by simp [Cfg.putOut]⟩
      · exact ⟨(h.same a ha).1, by simpa [Cfg.putOut, has] using (h.same a ha).2⟩,
    fun a ha => by
      have has : a ≠ s := fun e => hok (e ▸ ha)
      obtain ⟨x, q, h1, h2, h3, h4⟩ := h.pend a ha
      exact ⟨x, q, by simpa [Cfg.putOut, has] using h1, h2, h3,
        by simpa [Cfg.putOut, has] using h4⟩⟩
  dropOut := fun {σ τ s} h hok => ⟨h.tbl, h.rest, h.tok, fun a ha => by
      by_cases has : a = s
      · subst has
        exact ⟨(h.same a ha).1, by simp [Cfg.dropOut]⟩
      · exact ⟨(h.same a ha).1, by simpa [Cfg.dropOut, has] using (h.same a ha).2⟩,
    fun a ha => by
      have has : a ≠ s := fun e => hok (e ▸ ha)
      obtain ⟨x, q, h1, h2, h3, h4⟩ := h.pend a ha
      exact ⟨x, q, by simpa [Cfg.dropOut, has] using h1, h2, h3,
        by simpa [Cfg.dropOut, has] using h4⟩⟩

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_pool_dom (h : Unret P σ τ) : τ.pool.dom = σ.pool.dom ∪ P := by
  ext a
  by_cases ha : a ∈ P
  · obtain ⟨x, p, -, -, h3, -⟩ := h.pend a ha
    simp [ha, FMap.mem_dom_of_eq_some h3]
  · simp only [Finset.mem_union, ha, or_false, FMap.mem_dom_iff, (h.same a ha).1]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_out_dom (h : Unret P σ τ) : τ.out.dom = σ.out.dom \ P := by
  ext a
  by_cases ha : a ∈ P
  · obtain ⟨x, p, -, -, -, h4⟩ := h.pend a ha
    simp [ha, FMap.not_mem_dom_iff.2 h4]
  · simp only [Finset.mem_sdiff, ha, not_false_eq_true, and_true, FMap.mem_dom_iff,
      (h.same a ha).2]

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_sub_out (h : Unret P σ τ) : P ⊆ σ.out.dom := fun a ha => by
  obtain ⟨x, p, h1, -⟩ := h.pend a ha
  exact FMap.mem_dom_of_eq_some h1

theorem proof_prod (h : Unret P σ τ) {g z : Part 𝔸 W Fml} (hx : BigJoin (σ.part g) σ.slots z) :
    BigJoin (τ.part g) τ.slots z := by
  have hlk : τ.lk = σ.lk := congrArg Tbl.lk h.tbl
  have hth : τ.th = σ.th := congrArg Tbl.th h.tbl
  have hnp : ∀ s, s ∈ σ.pool.dom → s ∉ P := fun s hs hP => by
    obtain ⟨x, p, -, h2, -⟩ := h.pend s hP
    exact FMap.not_mem_dom_iff.2 h2 hs
  · have himg : σ.slots.image (slot P) = τ.slots := by
      ext j
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨i, hi, rfl⟩
        cases i with
        | thr s =>
          have hs : s ∈ σ.pool.dom := Cfg.thr_mem_slots.1 hi
          exact Cfg.thr_mem_slots.2 (by rw [h.proof_pool_dom]; exact Finset.mem_union_left _ hs)
        | tok s => exact Cfg.tok_mem_slots.2 (h.tok ▸ Cfg.tok_mem_slots.1 hi)
        | lock ℓ => exact Cfg.lock_mem_slots.2 (hlk ▸ Cfg.lock_mem_slots.1 hi)
        | ent a => exact Cfg.ent_mem_slots.2 (hth ▸ Cfg.ent_mem_slots.1 hi)
        | out s =>
          have hs : s ∈ σ.out.dom := Cfg.out_mem_slots.1 hi
          by_cases hP : s ∈ P
          · simp only [slot, hP, ite_true]
            exact Cfg.thr_mem_slots.2 (by rw [h.proof_pool_dom]; exact Finset.mem_union_right _ hP)
          · simp only [slot, hP, ite_false]
            exact Cfg.out_mem_slots.2 (by rw [h.proof_out_dom]; exact Finset.mem_sdiff.2 ⟨hs, hP⟩)
        | rest => exact Cfg.rest_mem_slots
        | env => exact Cfg.env_mem_slots
      · intro hj
        cases j with
        | thr s =>
          have hs : s ∈ τ.pool.dom := Cfg.thr_mem_slots.1 hj
          rw [h.proof_pool_dom] at hs
          by_cases hP : s ∈ P
          · exact ⟨.out s, Cfg.out_mem_slots.2 (h.proof_sub_out hP), by simp [slot, hP]⟩
          · exact ⟨.thr s, Cfg.thr_mem_slots.2 ((Finset.mem_union.1 hs).resolve_right hP), rfl⟩
        | tok s => exact ⟨.tok s, Cfg.tok_mem_slots.2 (h.tok ▸ Cfg.tok_mem_slots.1 hj), rfl⟩
        | lock ℓ => exact ⟨.lock ℓ, Cfg.lock_mem_slots.2 (hlk ▸ Cfg.lock_mem_slots.1 hj), rfl⟩
        | ent a => exact ⟨.ent a, Cfg.ent_mem_slots.2 (hth ▸ Cfg.ent_mem_slots.1 hj), rfl⟩
        | out s =>
          have hs : s ∈ τ.out.dom := Cfg.out_mem_slots.1 hj
          rw [h.proof_out_dom] at hs
          obtain ⟨hs, hP⟩ := Finset.mem_sdiff.1 hs
          exact ⟨.out s, Cfg.out_mem_slots.2 hs, by simp [slot, hP]⟩
        | rest => exact ⟨.rest, Cfg.rest_mem_slots, rfl⟩
        | env => exact ⟨.env, Cfg.env_mem_slots, rfl⟩
    rw [← himg]
    refine BigJoin.image (slot P) ?_ (τ.part g) ?_ hx
    · intro i hi j hj e
      have hi' : i ∈ σ.slots := Finset.mem_coe.1 hi
      have hj' : j ∈ σ.slots := Finset.mem_coe.1 hj
      cases i with
      | out s =>
        by_cases hP : s ∈ P
        · cases j with
          | out s' =>
            by_cases hP' : s' ∈ P
            · simp only [slot, hP, hP', ite_true] at e
              rw [Slot.thr.inj e]
            · simp [slot, hP, hP'] at e
          | thr s' =>
            simp only [slot, hP, ite_true] at e
            obtain rfl := Slot.thr.inj e
            exact (hnp s (Cfg.thr_mem_slots.1 hj') hP).elim
          | _ => simp [slot, hP] at e
        · cases j with
          | out s' =>
            by_cases hP' : s' ∈ P
            · simp [slot, hP, hP'] at e
            · simpa [slot, hP, hP'] using e
          | _ => simp [slot, hP] at e
      | thr s =>
        cases j with
        | out s' =>
          by_cases hP' : s' ∈ P
          · simp only [slot, hP', ite_true] at e
            obtain rfl := Slot.thr.inj e
            exact (hnp s (Cfg.thr_mem_slots.1 hi') hP').elim
          · simp [slot, hP'] at e
        | _ => exact e
      | tok s =>
        cases j with
        | out s' => by_cases hP' : s' ∈ P <;> simp [slot, hP'] at e
        | _ => exact e
      | lock ℓ =>
        cases j with
        | out s' => by_cases hP' : s' ∈ P <;> simp [slot, hP'] at e
        | _ => exact e
      | ent a =>
        cases j with
        | out s' => by_cases hP' : s' ∈ P <;> simp [slot, hP'] at e
        | _ => exact e
      | rest =>
        cases j with
        | out s' => by_cases hP' : s' ∈ P <;> simp [slot, hP'] at e
        | _ => exact e
      | env =>
        cases j with
        | out s' => by_cases hP' : s' ∈ P <;> simp [slot, hP'] at e
        | _ => exact e
    · intro i hi
      cases i with
      | thr s =>
        have hs : s ∉ P := hnp s (Cfg.thr_mem_slots.1 hi)
        simp [slot, Cfg.part, (h.same s hs).1]
      | tok s => simp [slot, Cfg.part, Cfg.tokPart, h.tok]
      | lock ℓ => simp [slot, Cfg.part, hlk]
      | ent a => simp [slot, Cfg.part, hth]
      | out s =>
        by_cases hP : s ∈ P
        · obtain ⟨x, p, h1, -, h3, -⟩ := h.pend s hP
          simp [slot, hP, Cfg.part, h1, h3]
        · simp [slot, hP, Cfg.part, (h.same s hP).2]
      | rest => exact h.rest
      | env => rfl

theorem proof_fitsAt (h : Unret P σ τ) {g z : Part 𝔸 W Fml} (hF : FitsAt sem σ g z) :
    FitsAt sem τ g z := by
  refine ⟨h.proof_prod hF.prod, by rw [h.tbl]; exact hF.agree, by rw [h.tbl]; exact hF.good, ?_⟩
  rw [h.proof_pool_dom, h.proof_out_dom]
  refine Finset.disjoint_left.2 fun a ha hb => ?_
  obtain ⟨hb, hP⟩ := Finset.mem_sdiff.1 hb
  exact Finset.disjoint_left.1 hF.out ((Finset.mem_union.1 ha).resolve_right hP) hb

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_ids (h : Unret P σ τ) : τ.pool.dom ∪ τ.out.dom ⊆ σ.pool.dom ∪ σ.out.dom := by
  rw [h.proof_pool_dom, h.proof_out_dom]
  intro a ha
  have hso : a ∈ P → a ∈ σ.out.dom := fun hP => h.proof_sub_out hP
  simp only [Finset.mem_union, Finset.mem_sdiff] at ha ⊢
  tauto

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_atBot (h : Unret P σ τ) (hb : σ.AtBot) : τ.AtBot := by
  obtain ⟨s, p, hs⟩ := hb
  have hsP : s ∉ P := fun hP => by
    obtain ⟨x, p', -, h2, -⟩ := h.pend s hP
    rw [h2] at hs
    cases hs
  exact ⟨s, p, (h.same s hsP).1.trans hs⟩

end Unret

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_out_eq {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    σ'.out = σ.out := by
  cases h <;> first | rfl | exact (hnr _ _ ‹_›).elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_out_eq {σ σ' : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hl : ∀ t x p o, l ≠ .cont t x p o) : σ'.out = σ.out := by
  cases h <;> first | rfl | exact (hl _ _ _ _ rfl).elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_unret {σ σ' τ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸}
    (h : Step M sem σ g s B N σ') (hU : Unret σ.out.dom σ τ) (hF : FitsAt sem σ g z)
    (hnr : ∀ x p, σ.pool.val s ≠ some (Tree.ret x, p)) :
    ∃ τ', Step M sem τ g s B N τ' ∧ Unret σ'.out.dom σ' τ' := by
  have hc := Unret.proof_carries (S := S) (W := W) (Fml := Fml) (X := X) σ.out.dom
  have hok : s ∉ σ.out.dom := Finset.disjoint_left.1 hF.out h.mem_pool
  rw [h.proof_out_eq hnr]
  refine h.carry hc hU hok hU.tbl (hU.same s hok).1 (by rw [hU.tok]) ?_ ?_ ?_
  · intro e he
    exact Cfg.prod_dropThr.1 ((hc.dropThr hU hok).proof_prod (Cfg.prod_dropThr.2 he))
  · intro a _ _ hap hao _ _
    rw [hU.proof_pool_dom, hU.proof_out_dom]
    exact ⟨fun hm => (Finset.mem_union.1 hm).elim hap hao,
      fun hm => hao (Finset.mem_sdiff.1 hm).1, hao⟩
  · intro c p r' _ hr
    have hd := hc.dropThr hU hok
    exact ⟨r', by rw [hU.rest]; exact hr, hd.tbl, rfl, hd.tok, hd.same, hd.pend⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Move.proof_unret {σ σ' τ : Cfg 𝔸 S W Fml X} {g g' : Part 𝔸 W Fml} {l : MvLbl 𝔸 W Fml X}
    (h : Move sem σ g l σ' g') (hU : Unret σ.out.dom σ τ) (hl : ∀ t x p o, l ≠ .cont t x p o) :
    ∃ τ', Move sem τ g l τ' g' ∧ Unret σ'.out.dom σ' τ' := by
  rw [h.proof_out_eq hl]
  exact h.carry (Unret.proof_carries σ.out.dom) hU hU.tbl
    (fun l₀ _ hd => hd.mono_right hU.proof_ids) (fun t x p o e => (hl t x p o e).elim)

end Unret

variable {Y Z : Type u}

omit [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fml] in
theorem proof_head_cont (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) {a : Tree (thrSigF 𝔸 Fml S).R Z}
    (ha : a ≠ ⊥) (hr : ∀ z, a ≠ Tree.ret z) : Head (Cont d) NoRes a (Tree.bind a d) := by
  rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨α, κ, rfl⟩
  · exact (ha rfl).elim
  · exact (hr x rfl).elim
  · rw [Tree.bind_node]
    exact .node fun r => rfl

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem proof_lrel_noRes_func {l : MvLbl 𝔸 W Fml Z} {l₀ l₁ : MvLbl 𝔸 W Fml Y}
    (h : LRel NoRes l l₀) (h' : LRel NoRes l l₁) : l₀ = l₁ := by
  cases h with
  | quiet => cases h'; rfl
  | node l₂ => cases h'; rfl
  | cont t p o hx => exact hx.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
theorem LRel.proof_not_cont {l₀ : MvLbl 𝔸 W Fml Y} {t : 𝔸} {z : Z} {p : Part 𝔸 W Fml}
    {o : Option Fml} (h : LRel NoRes (.cont t z p o) l₀) : False := by
  cases h with
  | cont _ _ _ hx => exact hx

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_sys_resume (E : Env 𝔸 W Fml Y) (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (F : E.Q → Prop) :
    sys M sem (E.resume M sem d F) = (W3r M sem E d).apart fun v => F v.2.2.2.2 := by
  refine Sys.ext' rfl ?_ rfl
  funext s acc s'
  apply propext
  constructor
  · intro h
    cases h with
    | mk hF hm hmv hfit hd =>
      rcases hm with ⟨hb, hacc⟩ | hm
      · exact Or.inl ⟨EMove.mk hF hb hmv hfit hd, hacc⟩
      · exact Or.inr (EMove.mk hF hm hmv hfit hd)
  · rintro (⟨h, hacc⟩ | h)
    · cases h with
      | mk hF hm hmv hfit hd =>
        exact EMove.mk (part := (E.resume M sem d F).part) hF (Or.inl ⟨hm, hacc⟩) hmv hfit hd
    · cases h with
      | mk hF hm hmv hfit hd =>
        exact EMove.mk (part := (E.resume M sem d F).part) hF (Or.inr hm) hmv hfit hd

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem JRel.proof_mono {E : Env 𝔸 W Fml Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ D₁' : Finset 𝔸}
    {σ₁ : Cfg 𝔸 S W Fml Y} {x : Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q}
    (h : JRel sem E u (D₁, σ₁, x)) (hD : D₁ ⊆ D₁') : JRel sem E u (D₁', σ₁, x) := by
  cases h with
  | mk hsp hside hfit hsub hids => exact JRel.mk hsp hside hfit (hsub.trans hD) (hids.trans hD)

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Cfg.proof_dropOut_eq_self {σ : Cfg 𝔸 S W Fml Y} {s : 𝔸} (h : σ.out.val s = none) :
    σ.dropOut s = σ := by
  have e : σ.out.erase s = σ.out := FMap.ext_val (funext fun a => by
    by_cases ha : a = s
    · subst ha
      simp [h]
    · simp [ha])
  simp [Cfg.dropOut, e]

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem Split.proof_shift {σ σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {s : 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y}
    {p : Part 𝔸 W Fml} (hsp : Split σ σ₁ σ₂) (hs : σ₁.pool.val s = some (c, p))
    (hso : σ₁.out.val s = none) :
    Split σ ((σ₁.dropThr s).dropTok s) ((σ₂.setThr s c p).putTok s (σ₁.tok.val s)) := by
  have hsm : s ∈ σ₁.pool.dom := FMap.mem_dom_of_eq_some hs
  refine ⟨hsp.tbl, hsp.nil, fun a => ?_, fun a => ?_, fun a ha => ?_, fun a ha => ?_, hsp.out,
    hsp.rest⟩
  · by_cases has : a = s
    · subst has
      refine Or.inr ⟨?_, by simp [Cfg.dropThr, Cfg.dropTok]⟩
      rw [hsp.pool.left hs]
      simp [Cfg.setThr, Cfg.putTok]
    · simpa [Cfg.dropThr, Cfg.dropTok, Cfg.setThr, Cfg.putTok, has] using hsp.pool a
  · by_cases has : a = s
    · subst has
      exact Or.inr ⟨(hsp.tok_left hsm).symm.trans (Cfg.putTok_tok_self _ _ _).symm,
        FMap.val_erase_self _ _⟩
    · have e1 : ((σ₁.dropThr s).dropTok s).tok.val a = σ₁.tok.val a :=
        FMap.val_erase_of_ne _ has
      have e2 : ((σ₂.setThr s c p).putTok s (σ₁.tok.val s)).tok.val a = σ₂.tok.val a :=
        Cfg.putTok_tok_of_ne _ has _
      rw [e1, e2]
      exact hsp.tok a
  · by_cases has : a = s
    · subst has
      exact FMap.val_erase_self _ _
    · refine (FMap.val_erase_of_ne _ has).trans (hsp.tokL a ?_)
      simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
        Finset.mem_insert] at ha ⊢
      tauto
  · have has : a ≠ s := by
      rintro rfl
      simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
        Finset.mem_erase] at ha
      rcases ha with ⟨h, -⟩ | h
      · exact h rfl
      · exact FMap.not_mem_dom_iff.2 hso h
    refine (Cfg.putTok_tok_of_ne _ has _).trans (hsp.tokR a ?_)
    simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
theorem JRel.proof_shift {E : Env 𝔸 W Fml Y} {u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q} {D₁ D₁' : Finset 𝔸}
    {σ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ g₁' : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    (h : JRel sem E u (D₁, σ₁, (σ₂, g₁, q))) (hs : σ₁.pool.val s = some (c, p))
    (hside' : BigJoin (((σ₂.setThr s c p).putTok s (σ₁.tok.val s)).part (E.part q))
      ((σ₂.setThr s c p).putTok s (σ₁.tok.val s)).slots g₁')
    (hD : D₁ ⊆ D₁') (hsD : s ∈ D₁') :
    JRel sem E u (D₁', (σ₁.dropThr s).dropTok s,
      ((σ₂.setThr s c p).putTok s (σ₁.tok.val s), g₁', q)) := by
  cases h with
  | @mk D _ σ _ _ _ _ hsp hside hfit hsub hids =>
    obtain ⟨z, hF⟩ := hfit
    have hso : σ₁.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some (hsp.pool.left hs))
        (hsp.out_sub_left hm)
    refine JRel.mk (hsp.proof_shift hs hso) hside' ⟨z, hF⟩ (hsub.trans hD) ?_
    intro a ha
    simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
      Finset.mem_insert] at ha
    rcases ha with (rfl | ha) | ha
    · exact hsD
    · exact hD (hids (Finset.mem_union_left _ ha))
    · exact hD (hids (Finset.mem_union_right _ ha))

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_resume_merge (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (W3r M sem E d).joined (sys M sem E) (BRel sem E d) rmeas where
  step := by
    rintro v u v' ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ (ha | hb)
    · cases ha with
      | @mk D₁ σ₁ σ₁' x s B N z hF hs hd =>
        have hsm : s ∈ σ₁.pool.dom := hs.mem_pool
        have hsP : s ∉ σ₁.out.dom := Finset.disjoint_left.1 hF.out hsm
        by_cases hret : ∃ y p, σ₁.pool.val s = some (Tree.ret y, p)
        · -- the thread returns
          obtain ⟨y, p, hsy⟩ := hret
          obtain ⟨rfl, rfl, rfl⟩ := hs.ret_inv hsy
          refine Or.inr ⟨⟨τ₁, ρ₁, hU.proof_ret hsy hsP (FMap.not_mem_dom_iff.1 hsP), hP,
            hJ.proof_mono (Finset.subset_union_left.trans Finset.subset_union_left), ?_⟩, ?_⟩
          · intro a ha
            have h1 := @hids a
            simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_insert, FMap.dom_erase, Finset.mem_union,
              Finset.mem_insert, Finset.mem_erase] at ha h1 ⊢
            rcases ha with ⟨-, ha⟩ | rfl | ha
            · exact Or.inl (Or.inl (h1 (Or.inl ha)))
            · exact Or.inl (Or.inl (h1 (Or.inl hsm)))
            · exact Or.inl (Or.inl (h1 (Or.inr ha)))
          · have h1 : 0 < σ₁.pool.dom.card := Finset.card_pos.2 ⟨s, hsm⟩
            simp only [rmeas, Cfg.dropThr, Cfg.putOut, FMap.dom_insert, FMap.dom_erase,
              Finset.card_erase_of_mem hsm, Finset.card_insert_of_notMem hsP]
            omega
        · -- another step
          have hnr : ∀ y p, σ₁.pool.val s ≠ some (Tree.ret y, p) := fun y p e => hret ⟨y, p, e⟩
          obtain ⟨τ₁', hsτ, hU'⟩ := hs.proof_unret hU hF hnr
          obtain ⟨ρ₁', hsY, hP'⟩ := hsτ.rel hP (fun c c' p hc hc' hcb => by
            obtain ⟨c'', hc'', hb⟩ := hP.thr hc
            obtain rfl : c' = c'' := (Prod.mk.inj (Option.some.inj (hc'.symm.trans hc''))).1
            rw [show c' = Tree.bind c d from hb]
            refine proof_head_cont d hcb fun y e => ?_
            rw [(hU.same s hsP).1, e] at hc
            exact hnr y p hc)
          have hY : (W3 M sem E).a (D₁, ρ₁, x) (D₁ ∪ N ∪ supp z.1, ρ₁', x) :=
            EStep.mk (hP.fitsAt (hU.proof_fitsAt hF)) hsY hd
          obtain ⟨u', hu', hJ'⟩ := (merge_sim hW hM).step _ _ _ hJ (Or.inl hY)
          refine Or.inl ⟨u', u', hu', Relation.ReflTransGen.refl, τ₁', ρ₁', hU', hP', hJ', ?_⟩
          exact hs.ids.trans (Finset.union_subset_union_left hids) |>.trans
            Finset.subset_union_left
    · cases hb with
      | @mk D₁ σ₁ σ₁' x x' B N l z hF hmv hm hfit hd =>
        cases hmv with
        | @thr _ _ _ _ _ l₀ hl hb =>
          obtain ⟨τ₁', hmτ, hU'⟩ := hm.proof_unret hU (fun t y p o e => (e ▸ hl).proof_not_cont)
          obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmτ.rel hP
          obtain rfl := proof_lrel_noRes_func hl hl'
          obtain ⟨z', hz'⟩ := hfit
          have hY : (W3 M sem E).b (D₁, ρ₁, x) (D₁ ∪ N ∪ supp z.1, ρ₁', x') :=
            EMove.mk (hP.fitsAt (hU.proof_fitsAt hF)) hb hmY ⟨z', hP'.fitsAt (hU'.proof_fitsAt hz')⟩ hd
          obtain ⟨u', hu', hJ'⟩ := (merge_sim hW hM).step _ _ _ hJ (Or.inr hY)
          refine Or.inl ⟨u', u', hu', Relation.ReflTransGen.refl, τ₁', ρ₁', hU', hP', hJ', ?_⟩
          intro a ha
          rw [hm.ids.1] at ha
          exact Finset.subset_union_left (Finset.subset_union_left (hids
            ((Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
              fun h => Finset.mem_union_right _ (hm.ids.2 h))))
        | @resume σ₂ g₁ g₁' q s y r o hs₂ hs₂' hside' =>
          -- the result goes on
          obtain ⟨hso, rfl, -, rfl⟩ := hm.cont_inv
          have hsm : s ∈ σ₁.out.dom := FMap.mem_dom_of_eq_some hso
          obtain ⟨y', p', h1, -, h3, -⟩ := hU.pend s hsm
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hso.symm.trans h1))
          obtain ⟨c', hc', hb⟩ := hP.thr h3
          obtain rfl : c' = d y := by
            rw [show c' = Tree.bind (Tree.ret y) d from hb, Tree.ret_bind]
          have hsD : s ∈ D₁ := hids (Finset.mem_union_right _ hsm)
          have e : ρ₁.tok.val s = σ₁.tok.val s := by rw [hP.tok, hU.tok]
          rw [← e] at hside'
          have hJ' := hJ.proof_shift (D₁' := D₁ ∪ ∅ ∪ supp z.1) hc' hside'
            (Finset.subset_union_left.trans Finset.subset_union_left)
            (Finset.subset_union_left (Finset.subset_union_left hsD))
          rw [e] at hJ'
          refine Or.inr ⟨⟨(τ₁.dropThr s).dropTok s, (ρ₁.dropThr s).dropTok s, hU.proof_resume hsm,
            (hP.dropThr s).dropTok s, hJ', ?_⟩, ?_⟩
          · intro a ha
            have h1 := @hids a
            simp only [Cfg.dropOut, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
              Finset.mem_erase] at ha h1 ⊢
            rcases ha with ha | ⟨-, ha⟩
            · exact Or.inl (Or.inl (h1 (Or.inl ha)))
            · exact Or.inl (Or.inl (h1 (Or.inr ha)))
          · have h1 : 0 < σ₁.out.dom.card := Finset.card_pos.2 ⟨s, hsm⟩
            simp only [rmeas, Cfg.dropOut, Cfg.dropTok, FMap.dom_erase,
              Finset.card_erase_of_mem hsm]
            omega
  move := by
    rintro v u acc v' ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ hmove
    cases hmove with
    | @mk D₁ σ₁ σ₁' x x' B N l z hF hmv hm hfit hd =>
      obtain ⟨l₀, hl, hb⟩ := hmv
      obtain ⟨τ₁', hmτ, hU'⟩ := hm.proof_unret hU (fun t y p o e => (e ▸ hl).proof_not_cont)
      obtain ⟨l', ρ₁', hmY, hP', hl'⟩ := hmτ.rel hP
      obtain rfl := proof_lrel_noRes_func hl hl'
      obtain ⟨z', hz'⟩ := hfit
      have hY : (W3 M sem E).m (D₁, ρ₁, x) acc (D₁ ∪ N ∪ supp z.1, ρ₁', x') :=
        EMove.mk (hP.fitsAt (hU.proof_fitsAt hF)) hb hmY ⟨z', hP'.fitsAt (hU'.proof_fitsAt hz')⟩ hd
      obtain ⟨b', u', hu', hb', hJ'⟩ := (merge_sim hW hM).move _ _ _ _ hJ hY
      refine ⟨b', u', hu', hb', τ₁', ρ₁', hU', hP', hJ', ?_⟩
      intro a ha
      rw [hm.ids.1] at ha
      exact Finset.subset_union_left (Finset.subset_union_left (hids
        ((Finset.mem_union.1 ha).elim (Finset.mem_union_left _)
          fun h => Finset.mem_union_right _ (hm.ids.2 h))))
  bot := by
    rintro v u ⟨τ₁, ρ₁, hU, hP, hJ, hids⟩ hbot
    refine ⟨u, Relation.ReflTransGen.refl, (merge_sim hW hM).bot _ _ hJ ?_⟩
    rcases hbot with h₁ | h₂
    · obtain ⟨s, p, hs⟩ := hU.proof_atBot h₁
      obtain ⟨c', hc', hb⟩ := hP.thr hs
      refine Or.inl ⟨s, p, ?_⟩
      rw [hc', show c' = Tree.bind ⊥ d from hb, Tree.bot_bind]
    · exact Or.inr h₂

omit [Nominal 𝔸 Y] [Nominal 𝔸 Z] in
theorem proof_resume_norm {E : Env 𝔸 W Fml Y} {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (D₁ : Finset 𝔸)
    {σ : Cfg 𝔸 S W Fml Y} {q : E.Q} {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y}
    {g₁ z₀ : Part 𝔸 W Fml} {s : 𝔸} {y : Z} {p : Part 𝔸 W Fml}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z₀)
    (hs : σ₁.pool.val s = some (Tree.ret y, p)) :
    ∃ g₁', (W3r M sem E d).a (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q)) ∧
      (W3r M sem E d).b (D₁ ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).putOut s y p, (σ₂, g₁, q))
        (D₁ ∪ ∅ ∪ supp z₀.1 ∪ ∅ ∪ supp z₀.1, (σ₁.dropThr s).dropTok s,
          ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s), g₁', q)) ∧
      PRel (Cont d) NoRes ((σ₁.dropThr s).dropTok s) ((ρ₁.dropThr s).dropTok s) ∧
      Split σ ((ρ₁.dropThr s).dropTok s) ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)) ∧
      BigJoin (((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)).part (E.part q))
        ((σ₂.setThr s (d y) p).putTok s (σ₁.tok.val s)).slots g₁' := by
  have hF₁ : FitsAt sem σ₁ g₁ z₀ := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  have hsm : s ∈ σ₁.pool.dom := FMap.mem_dom_of_eq_some hs
  have hso : σ₁.out.val s = none :=
    FMap.not_mem_dom_iff.1 (Finset.disjoint_left.1 hF₁.out hsm)
  obtain ⟨c', hρs, hb⟩ := hP.thr hs
  obtain rfl : c' = d y := by
    rw [show c' = Tree.bind (Tree.ret y) d from hb, Tree.ret_bind]
  have hs₂ : σ₂.pool.val s = none := hsp.pool.right_none hρs
  have hs₂' : s ∉ σ₂.out.dom := fun hm => Finset.disjoint_left.1 hF.out
    (FMap.mem_dom_of_eq_some (hsp.pool.left hρs)) (hsp.out_sub_right hm)
  -- the thread returns
  have hstep : Step M sem σ₁ g₁ s ∅ ∅ ((σ₁.dropThr s).putOut s y p) := Step.ret hs
  obtain ⟨z', hz'⟩ := hstep.fits ⟨z₀, hF₁⟩
  have hU : Unret (insert s ∅) ((σ₁.dropThr s).putOut s y p) σ₁ :=
    (Unret.refl σ₁).proof_ret hs (Finset.notMem_empty s) hso
  obtain rfl : z' = z₀ := (hU.proof_fitsAt hz').prod.func hF₁.prod
  have ho' : ((σ₁.dropThr s).putOut s y p).out.val s = some (y, p) := by simp [Cfg.putOut]
  obtain ⟨p', g₁', hp', hj⟩ := Cfg.cont_exists hz'.prod ho'
  have hk₂ : σ₂.tok.val s = none :=
    hsp.tokR s (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some hρs))
  have hp'' : Join p (optTok W s (σ₁.tok.val s)) p' := hp'
  have hside' := Cfg.bigJoin_resume (c := d y) hside (FMap.not_mem_dom_iff.2 hs₂) hk₂ hp'' hj
  have hρo : ρ₁.out.val s = none := FMap.not_mem_dom_iff.1 fun hm =>
    Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some (hsp.pool.left hρs))
      (hsp.out_sub_left hm)
  have hsp' := hsp.proof_shift hρs hρo
  rw [hP.tok] at hsp'
  have hP' := (hP.dropThr s).dropTok s
  have hdrop : (((σ₁.dropThr s).putOut s y p).dropOut s).dropTok s =
      (σ₁.dropThr s).dropTok s := by
    rw [Cfg.dropOut_putOut_self]
    exact congrArg (fun ρ : Cfg 𝔸 S W Fml Z => ρ.dropTok s)
      (Cfg.proof_dropOut_eq_self (σ := σ₁.dropThr s) hso)
  have hfit₂ : Fits sem ((σ₁.dropThr s).dropTok s) g₁' :=
    ⟨z', hP'.fitsAt_iff.1 (hsp'.fitsAt_left hside' hF)⟩
  refine ⟨g₁', EStep.mk hF₁ hstep (Finset.disjoint_empty_left _), ?_, hP', hsp', hside'⟩
  have hm : Move sem ((σ₁.dropThr s).putOut s y p) g₁ (.cont s y p (σ₁.tok.val s))
      ((((σ₁.dropThr s).putOut s y p).dropOut s).dropTok s) g₁' := Move.cont ho' hp' hj
  rw [hdrop] at hm
  exact EMove.mk hz' (RsThr.resume (FMap.not_mem_dom_iff.2 hs₂) hs₂' hside') hm hfit₂
    (Finset.disjoint_empty_left _)

omit [Nominal 𝔸 Z] in
theorem proof_resume_split_b (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hsafe : M.SafeD sem Q Sp D₀ c p) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom := by
  obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
    hs.split_right hW hsp hside hF hsafe hdB hs₂
  obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
  obtain ⟨z', hF'⟩ := hs.fits ⟨z, hF⟩
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  exact ⟨σ₁', ρ₁', σ₂', g₁', EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ
    ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd₁, hP'.flip, hsp', hside', hb.ids, by
      rw [hmZ.ids.1]
      exact Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2⟩

omit [Nominal 𝔸 Z] in
theorem proof_resume_split (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRel M sem E d) (fun _ => 0) where
  step := by
    rintro u ⟨D₁, σ₁, σ₂, g₁, q'⟩ u' ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ hstep
    have hG' := EStep.good hstep hG
    cases hstep with
    | @mk D σ σ' q s B N z hF hs hd =>
      cases hJ with
      | mk hsp hside hfit hsub hids =>
        have hD₁ : D₁ ⊆ D ∪ supp z.1 := hsubD z hF
        have hd₁ : Disjoint B (D₁ ∪ supp z.1) :=
          hd.mono_right (Finset.union_subset hD₁ Finset.subset_union_right)
        have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
        have hsub' : ∀ D₂ : Finset 𝔸, D ⊆ D₂ → D₂ ⊆ D ∪ supp z.1 →
            D ∪ N ∪ supp z.1 ⊆ D₂ ∪ N ∪ supp z.1 ∧
            ∀ z₁ : Part 𝔸 W Fml, D₂ ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 ∪ supp z₁.1 := by
          intro D₂ h1 h2
          refine ⟨Finset.union_subset_union_left (Finset.union_subset_union_left h1),
            fun z₁ a ha => ?_⟩
          have := @h2 a
          simp only [Finset.mem_union] at ha this ⊢
          tauto
        obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
        rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
        · -- a thread of the first pool
          obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
          by_cases hret : ∃ y, a = Tree.ret y
          · -- it has come to `ret`: it returns, its result goes on, and it takes its step
            obtain ⟨y, rfl⟩ := hret
            obtain ⟨g₁', ha₁, hb₁, hP₂, hsp₂, hside₂⟩ := proof_resume_norm D₁ hP hsp hside hF ha
            obtain rfl : c = d y := by
              rw [show c = Tree.bind (Tree.ret y) d from hca, Tree.ret_bind]
            have hD₂ : D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1 ⊆ D ∪ supp z.1 := by
              intro a ha
              have := @hD₁ a
              simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha this ⊢
              tauto
            obtain ⟨σ₁', ρ₁', σ₂', g₁'', hb₂, hP', hsp', hside', hids', hpool⟩ :=
              proof_resume_split_b hW (D₁ := D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1) hP₂ hsp₂ hside₂ hF hs
                (FMap.val_insert_self _ _ _) (hG.safe s _ p hsc)
                (hd.mono_right Finset.subset_union_left)
                (hd.mono_right (Finset.union_subset hD₂ Finset.subset_union_right))
            have hDD₂ : D ⊆ D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1 := fun a ha => by
              simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inl (hDD ha))))
            refine Or.inl ⟨_, _, Or.inl ha₁, Relation.ReflTransGen.head (Or.inr hb₁)
              (Relation.ReflTransGen.single (Or.inr hb₂)), ρ₁', hP',
              JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, (hsub' _ hDD₂ hD₂).1,
              fun z₁ _ => (hsub' _ hDD₂ hD₂).2 z₁, hG', ?_⟩
            · have h2 : s ∈ D₁ := hpids (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ha))
              refine hids'.trans fun a ha => ?_
              have h1 := @hids a
              simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
                Finset.mem_insert, Finset.notMem_empty, or_false] at ha h1 ⊢
              rcases ha with ((rfl | ha) | ha) | ha
              · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (h1 (Or.inl ha)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (h1 (Or.inr ha)))))
              · exact Or.inl (Or.inr ha)
            · refine hpool.trans fun a ha => ?_
              have h1 := @hpids a
              simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
                Finset.mem_erase] at ha h1 ⊢
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1 (ha.imp And.right id)))))))
          · -- it takes its step
            obtain ⟨ρ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
            obtain ⟨σ₁', hsZ, hP'⟩ := hs'.rel hP.flip (fun c₀ a₀ p₀ hc₀ ha₀ hcb => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc₀.symm.trans hs₁))
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ha₀.symm.trans ha))
              rw [show c₀ = Tree.bind a₀ d from hca] at hcb ⊢
              exact (proof_head_cont d (fun e => hcb (by rw [e, Tree.bot_bind]))
                (fun y e => hret ⟨y, e⟩)).flip)
            have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
            refine Or.inl ⟨(D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁, q)), _,
              Or.inl (EStep.mk hF₁ hsZ hd₁), Relation.ReflTransGen.refl, ρ₁', hP'.flip,
              JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
                (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
              (hsub' _ hDD hD₁).1, fun z₁ _ => (hsub' _ hDD hD₁).2 z₁, hG', ?_⟩
            exact hsZ.ids.trans ((Finset.union_subset_union_left hpids).trans
              Finset.subset_union_left)
        · -- a thread of the pool beside `E`
          obtain ⟨σ₁', ρ₁', σ₂', g₁', hb₂, hP', hsp', hside', hids', hpool⟩ :=
            proof_resume_split_b hW (D₁ := D₁) hP hsp hside hF hs hs₂ (hG.safe s c p hsc)
              (hd.mono_right Finset.subset_union_left) hd₁
          refine Or.inl ⟨_, _, Or.inr hb₂, Relation.ReflTransGen.refl, ρ₁', hP',
            JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, (hsub' _ hDD hD₁).1,
            fun z₁ _ => (hsub' _ hDD hD₁).2 z₁, hG', ?_⟩
          · exact hids'.trans ((Finset.union_subset_union_left hids).trans
              Finset.subset_union_left)
          · exact hpool.trans (hpids.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))
  move := by
    rintro u ⟨D₁, σ₁, σ₂, g₁, q₀⟩ acc u' ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ hmove
    have hG' := EMove.good hmove hG
    cases hmove with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit' hd =>
      cases hJ with
      | mk hsp hside hfit hsub hids =>
        have hD₁ : D₁ ⊆ D ∪ supp z.1 := hsubD z hF
        have hd₁ : Disjoint B (D₁ ∪ supp z.1) :=
          hd.mono_right (Finset.union_subset hD₁ Finset.subset_union_right)
        have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
        have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp z.1 :=
          hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hsub₁ : D ∪ N ∪ supp z.1 ⊆ D₁ ∪ N ∪ supp z.1 :=
          Finset.union_subset_union_left (Finset.union_subset_union_left hDD)
        have hsub₂ : ∀ z₁ : Part 𝔸 W Fml,
            D₁ ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 ∪ supp z₁.1 := fun z₁ a ha => by
          have := @hD₁ a
          simp only [Finset.mem_union] at ha this ⊢
          tauto
        rcases hmv.split_env hfit' hsp hside with
          ⟨ρ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
        · obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv₁.rel hP.flip
          obtain ⟨z', hF'⟩ := hfit'
          refine ⟨acc, (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁', q')),
            EMove.mk hF₁ ⟨l, hl.flip, BsEnv.env hmE hnew hmv.ok hside'⟩ hmZ
              ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd₁,
            fun h => h, ρ₁', hP'.flip, JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids',
            hsub₁, fun z₁ _ => hsub₂ z₁, hG', ?_⟩
          show σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ _
          rw [hmZ.ids.1]
          exact (Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2).trans
            (hpids.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        · refine ⟨acc, (D₁ ∪ N ∪ supp z.1, σ₁, ((σ₂.dropOut s).dropTok s, g₁, q')),
            EMove.mk hF₁ ⟨.quiet, .quiet, BsEnv.take hmE ho₂ hr hj hside'⟩ (Move.quiet rfl)
              ⟨z, hF₁⟩ hd₁,
            fun h => h, ρ₁, hP, JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_,
            hsub₁, fun z₁ _ => hsub₂ z₁, hG',
            hpids.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
            hids'
  bot := by
    rintro ⟨D, σ, q⟩ ⟨D₁, σ₁, σ₂, g₁, q₀⟩ ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ ⟨s, p, hs⟩
    cases hJ with
    | mk hsp hside hfit hsub hids =>
      rcases hsp.pool.cases hs with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
      · obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
        rcases Tree.cases a with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, Or.inl ⟨s, p, ha⟩⟩
        · obtain ⟨z, hF⟩ := hG.fits
          obtain ⟨g₁', ha₁, hb₁, -, -, -⟩ := proof_resume_norm (M := M) D₁ hP hsp hside hF ha
          refine ⟨_, Relation.ReflTransGen.head (Or.inl ha₁)
            (Relation.ReflTransGen.single (Or.inr hb₁)), Or.inr ⟨s, p, ?_⟩⟩
          have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = d y := by
            rw [show (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.ret y) d from hca,
              Tree.ret_bind]
          rw [e]
          exact FMap.val_insert_self _ _ _
        · have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.node α κ) d := hca
          rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e).elim
      · exact ⟨_, Relation.ReflTransGen.refl, Or.inr ⟨s, p, hs₂⟩⟩

section Named

omit [DecidableEq 𝔸] [Infinite 𝔸] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)]
  [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem LRel.proof_smul_noRes (π : FinPerm 𝔸) {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y}
    (h : LRel NoRes l l₀) : LRel NoRes (π • l) (π • l₀) := by
  cases h with
  | quiet => exact .quiet
  | node l₁ => exact .node (π • l₁)
  | cont t p o hx => exact hx.elim

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] in
theorem LRel.proof_names_noRes {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) :
    l.given = l₀.given ∧ l.names = l₀.names := by
  cases h with
  | quiet => exact ⟨rfl, rfl⟩
  | node l₁ => exact ⟨rfl, rfl⟩
  | cont t p o hx => exact hx.elim

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  [Nominal 𝔸 Z] in
theorem LRel.proof_made_noRes {l : MvLbl 𝔸 W Fml Z} {l₀ : MvLbl 𝔸 W Fml Y} (h : LRel NoRes l l₀) :
    l.made = l₀.made := by
  cases h with
  | quiet => rfl
  | node l₁ => rfl
  | cont t p o hx => exact hx.elim

theorem Env.Named.proof_resume (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {G sd : Finset 𝔸} {F : E.Q → Prop}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} (hd : FunSupports (↑sd : Set 𝔸) d) (hsd : sd ⊆ G)
    (hN : E.Named G) (hF : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, F q → F (π • q)) :
    (E.resume M sem d F).Named G where
  part π hπ x := rfl
  move π hπ x B N l acc x' hm := by
    have hm' : (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, hacc⟩ | ⟨l₀, hl, hm'⟩
    · refine Or.inl ⟨?_, fun h => hF π hπ _ (hacc h)⟩
      cases hr with
      | thr hl hb => exact RsThr.thr (hl.proof_smul_noRes π) (hb.smul hE hsem hN hπ)
      | @resume σ₂ g₁ g₁' q s z r o hsp hso hprod =>
        have hdz : π • d z = d (π • z) := hd π (fun a ha => hπ a (hsd ha)) z
        have h1 : RsThr M sem E d (π • σ₂, π • g₁, π • q) ∅ ∅
            (.cont (π s) (π • z) (π • r) (π • o))
            (((π • σ₂).setThr (π s) (d (π • z)) (π • r)).putTok (π s) (π • o), π • g₁',
              π • q) := by
          refine RsThr.resume (fun h => hsp (FMap.mem_smul_dom.1 h))
            (fun h => hso (FMap.mem_smul_dom.1 h)) ?_
          have h2 := Cfg.prod_smul π hprod
          rw [← Cfg.slots_smul, Cfg.smul_putTok, Cfg.smul_setThr, hdz, ← hN.part π hπ] at h2
          exact h2
        rw [← hdz, ← Cfg.smul_setThr, ← Cfg.smul_putTok] at h1
        exact h1
    · exact Or.inr ⟨π • l₀, hl.proof_smul_noRes π, hm'.smul hsem hN hπ⟩
  known x B N l acc x' hm := by
    have hm' : (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, -, hm'⟩
    · cases hr with
      | thr _ hb => exact hb.known hW
      | resume _ _ _ => exact Finset.Subset.refl _
    · exact hm'.known hN
  made s x B N l acc x' hGs hx hm := by
    have hm' : (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, hl, hm'⟩
    · cases hr with
      | thr hl hb =>
        obtain ⟨h1, h2⟩ := hb.made hW hM hI hN hGs hx
        obtain ⟨e1, e2⟩ := hl.proof_names_noRes
        rw [e1]
        exact ⟨h1, MvLbl.supports_iff.2 (e2 ▸ MvLbl.supports_iff.1 h2)⟩
      | @resume σ₂ g₁ g₁' q t z r o hsp hso hprod =>
        have hσ : Supports (↑s : Set 𝔸) σ₂ := fun π hπ => congrArg Prod.fst (hx π hπ)
        have hq : Supports (↑s : Set 𝔸) q := fun π hπ => congrArg (fun y => y.2.2) (hx π hπ)
        have hss : s ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
          Finset.subset_union_left.trans Finset.subset_union_left
        have hgv : (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given
            ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := Finset.subset_union_right
        have ht : t ∈ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given :=
          hgv (Finset.mem_union_left _ (Finset.mem_singleton_self t))
        have hz : Supports (↑(s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸) z :=
          supports_iff_supp.2 fun a ha =>
            hgv (Finset.mem_union_right _ (Finset.mem_union_left _ ha))
        have hr : supp r ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
          hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ha)))
        have ho : supp o ⊆ s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given := fun a ha =>
          hgv (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ha)))
        have hdz : Supports (↑(s ∪ ∅ ∪ (MvLbl.cont t z r o : MvLbl 𝔸 W Fml Z).given) : Set 𝔸)
            (d z) := fun π hπ => by
          rw [hd π (fun a ha => hπ a (Finset.mem_coe.2 (hss (hGs (hsd ha))))) z, hz π hπ]
        have hq' := hq.mono (Finset.coe_subset.2 hss)
        have h1 := Cfg.supports_putTok (Cfg.supports_setThr (hσ.mono (Finset.coe_subset.2 hss))
          (Finset.mem_coe.2 ht) hdz (supports_iff_supp.2 hr)) (Finset.mem_coe.2 ht)
          (supports_iff_supp.2 ho)
        exact ⟨supports_pair h1 (supports_pair (Cfg.supports_prod h1
          (supports_iff_supp.2 (hN.supp_part (hGs.trans hss) hq')) hprod) hq'),
          MvLbl.supports_iff.2 hgv⟩
    · obtain ⟨h1, h2⟩ := hm'.made hN hGs hx
      obtain ⟨e1, e2⟩ := hl.proof_names_noRes
      rw [e1]
      exact ⟨h1, MvLbl.supports_iff.2 (e2 ▸ MvLbl.supports_iff.1 h2)⟩
  fresh x B N l acc x' hm := by
    have hm' : (RsThr M sem E d x B N l x' ∧ (acc = true → F x.2.2)) ∨
        ∃ l₀, LRel NoRes l l₀ ∧ BsEnv sem E x B N l₀ acc x' := hm
    rcases hm' with ⟨hr, -⟩ | ⟨l₀, hl, hm'⟩
    · cases hr with
      | thr hl hb =>
        rw [hl.proof_made_noRes]
        exact hb.fresh
      | resume _ _ _ => exact Finset.empty_subset _
    · rw [hl.proof_made_noRes]
      exact hm'.fresh hN

end Named

end Pool

end SSA
