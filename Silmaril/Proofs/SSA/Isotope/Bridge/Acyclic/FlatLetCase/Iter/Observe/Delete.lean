module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenRow.Thms

/-! # Proofs: deleting the terminating silent rows, farthest first -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

section Rank

variable {Φ : Type} {n exits : Nat} (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool)

/-- **Rank drops by one along a forward into a terminating row.** -/
theorem termRank_next {r s : Fin n} (h : fwdNext g silent r = some s) (hs : diverges g silent s = false) :
    termRank g silent r = termRank g silent s + 1 := by
  have hsil := (fwdNext_silent' g silent h).2
  have hn : (iterNext g silent s n).isSome = false := by
    simpa [diverges, hsil] using hs
  have hstep : ∀ k, iterNext g silent r (k + 1) = iterNext g silent s k := fun k => by
    rw [Nat.add_comm, iterNext_add']
    simp [iterNext, h]
  have e₁ : termRank g silent r = (List.range n).countP (fun k => (iterNext g silent s k).isSome) + 1 := by
    unfold termRank
    rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
    simp only [Function.comp_def, hstep]
    simp [iterNext]
  have e₂ : termRank g silent s = (List.range n).countP (fun k => (iterNext g silent s k).isSome) := by
    unfold termRank
    rw [List.range_succ, List.countP_append]
    simp [hn]
  omega

theorem mem_deletionOrder {s : Fin n} : s ∈ deletionOrder g silent ↔ terminates g silent s = true := by
  simp [deletionOrder]

theorem deletionOrder_pairwise :
    (deletionOrder g silent).Pairwise fun a b => termRank g silent b ≤ termRank g silent a := by
  have h := List.pairwise_mergeSort (le := fun a b => decide (termRank g silent b ≤ termRank g silent a))
    (fun a b c hab hbc => by simp only [decide_eq_true_eq] at *; omega)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    ((List.finRange n).filter (terminates g silent))
  exact h.imp fun hab => by simpa using hab

theorem deletionOrder_nodup : (deletionOrder g silent).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.mpr ((List.nodup_finRange n).filter _)

end Rank

section Step

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {silent : Fin n → Bool}

omit [HasTy Φ (Ty α)] in
/-- A jump from a forwarding row to silent `s` is a forward to `s`. -/
theorem fwdNext_of_target (hF : SilentFwd g R silent) {r s : Fin n} (hr : silent r = true) (hs : silent s = true)
    (h : s ∈ targets (g.block r)) : fwdNext g silent r = some s := by
  obtain ⟨i, a, hb, _⟩ := hF.fwd r hr
  rw [hb] at h
  have hi : i.val = s.val := by
    simp only [targets] at h
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left, List.mem_singleton] at h; subst h; rfl
    | right i => simp at h
  unfold fwdNext
  simp [hr, hb, Flat.fwdLabel, hi, hs]

omit [HasTy Φ (Ty α)] in
/-- **The ordered-deletion invariant.** Rows are processed farthest first.
Remaining silent rows keep their blocks, processed rows are dead, and
one-request blocks stay one-request. -/
theorem delete_invariant (hF : SilentFwd g R silent) :
    ∀ (L : List (Fin n)) (gc : FiniteCFG Φ n exits 0) (P : Fin n → Prop),
      (∀ r, silent r = true → ¬ P r → gc.block r = g.block r) →
      (∀ p, P p → p ∉ targets gc.entry ∧ ∀ k, p ∉ targets (gc.block k)) →
      (∀ p, P p → silent p = true ∧ diverges g silent p = false) →
      (∀ p, P p → ∀ s ∈ L, termRank g silent s ≤ termRank g silent p) →
      (∀ s ∈ L, silent s = true ∧ diverges g silent s = false ∧ ¬ P s) →
      (∀ t, silent t = true → diverges g silent t = false → P t ∨ t ∈ L) →
      L.Pairwise (fun a b => termRank g silent b ≤ termRank g silent a) → L.Nodup →
      NoSelfAlong gc L ∧
      (∀ r, silent r = true → ¬ P r → r ∉ L → (gc.inlineRowsAll L).block r = g.block r) ∧
      (∀ p, P p ∨ p ∈ L → p ∉ targets (gc.inlineRowsAll L).entry ∧
        ∀ k, p ∉ targets ((gc.inlineRowsAll L).block k)) ∧
      (∀ k, oneRequestBlock (gc.block k) = true → oneRequestBlock ((gc.inlineRowsAll L).block k) = true)
  | [], gc, P, H1, H2, _, _, _, _, _, _ =>
    ⟨trivial, fun r hr hp _ => H1 r hr hp, fun p hp => H2 p (hp.resolve_right (by simp)), fun _ h => h⟩
  | s :: L, gc, P, H1, H2, H3, H4, H5, H6, hsort, hnd => by
    obtain ⟨hsil, hdiv, hnp⟩ := H5 s (by simp)
    have hbs : gc.block s = g.block s := H1 s hsil hnp
    have hself : s ∉ targets (gc.block s) := hbs ▸ terminating_noSelf' hF hsil hdiv
    have hK : Flat.opFree (gc.block s) = true := by
      obtain ⟨i, a, hb, ha⟩ := hF.fwd s hsil
      rw [hbs, hb]; exact ha
    have hsortc := List.pairwise_cons.mp hsort
    have hndc := List.nodup_cons.mp hnd
    -- no remaining silent row targets `s`
    have hnoin : ∀ r, silent r = true → ¬ P r → r ≠ s → s ∉ targets (g.block r) := by
      intro r hr hpr hrs hmem
      have hrs' := fwdNext_of_target hF hr hsil hmem
      by_cases hdr : diverges g silent r = true
      · have := diverges_next' g silent hdr hrs'
        rw [hdiv] at this; cases this
      · simp only [Bool.not_eq_true] at hdr
        have hrL : r ∈ L := by
          rcases H6 r hr hdr with h | h
          · exact absurd h hpr
          · simpa [hrs] using h
        have := hsortc.1 r hrL
        have := termRank_next g silent hrs' hdiv
        omega
    -- the inlined code `gc.block s` jumps to no processed row
    have hKP : ∀ p, P p → p ∉ targets (gc.block s) := by
      intro p hp hmem
      obtain ⟨hps, hpd⟩ := H3 p hp
      rw [hbs] at hmem
      have hsp := fwdNext_of_target hF hsil hps hmem
      have := H4 p hp s (by simp)
      have := termRank_next g silent hsp hpd
      omega
    have ih := delete_invariant hF L (gc.inlineRowAll s) (fun p => P p ∨ p = s)
      (fun r hr hp => by
        simp only [not_or] at hp
        show Flat.inlineRow s (gc.block s) (gc.block r) = g.block r
        rw [H1 r hr hp.1]
        exact inlineRow_noTarget' s _ _ (hnoin r hr hp.1 hp.2))
      (fun p hp => by
        rcases hp with hp | rfl
        · refine ⟨fun hm => ?_, fun k hm => ?_⟩
          · rcases targets_inlineRow' s (gc.block s) gc.entry p hm with ⟨h₁, _⟩ | h₁
            · exact (H2 p hp).1 h₁
            · exact hKP p hp h₁
          · rcases targets_inlineRow' s (gc.block s) (gc.block k) p hm with ⟨h₁, _⟩ | h₁
            · exact (H2 p hp).2 k h₁
            · exact hKP p hp h₁
        · exact inlineRowAll_dead' p hself)
      (fun p hp => by
        rcases hp with hp | rfl
        · exact H3 p hp
        · exact ⟨hsil, hdiv⟩)
      (fun p hp s' hs' => by
        rcases hp with hp | rfl
        · exact H4 p hp s' (by simp [hs'])
        · exact hsortc.1 s' hs')
      (fun s' hs' => by
        obtain ⟨h₁, h₂, h₃⟩ := H5 s' (by simp [hs'])
        refine ⟨h₁, h₂, ?_⟩
        rintro (h | rfl)
        · exact h₃ h
        · exact hndc.1 hs')
      (fun t ht htd => by
        rcases H6 t ht htd with h | h
        · exact .inl (.inl h)
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl (.inr rfl)
          · exact .inr h)
      hsortc.2 hndc.2
    refine ⟨⟨hself, ih.1⟩, fun r hr hp hrL => ih.2.1 r hr (by
        rintro (h | rfl)
        · exact hp h
        · exact hrL (by simp)) (fun h => hrL (by simp [h])),
      fun p hp => ih.2.2.1 p (by
        rcases hp with hp | hp
        · exact .inl (.inl hp)
        · simp only [List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact .inl (.inr rfl)
          · exact .inr hp),
      fun k hk => ih.2.2.2 k (oneRequestBlock_inlineRow' s _ hK _ hk)⟩

omit [HasTy Φ (Ty α)] in
/-- The invariant for the whole deletion order. -/
theorem deletion_invariant (hF : SilentFwd g R silent) :
    NoSelfAlong g (deletionOrder g silent) ∧
    (∀ r, silent r = true → terminates g silent r = false →
      (g.inlineRowsAll (deletionOrder g silent)).block r = g.block r) ∧
    (∀ p, terminates g silent p = true → p ∉ targets (g.inlineRowsAll (deletionOrder g silent)).entry ∧
      ∀ k, p ∉ targets ((g.inlineRowsAll (deletionOrder g silent)).block k)) ∧
    (∀ k, oneRequestBlock (g.block k) = true →
      oneRequestBlock ((g.inlineRowsAll (deletionOrder g silent)).block k) = true) := by
  have h := delete_invariant hF (deletionOrder g silent) g (fun _ => False) (fun _ _ _ => rfl)
    (fun _ h => h.elim) (fun _ h => h.elim) (fun _ h => h.elim)
    (fun s hs => by
      have := (mem_deletionOrder g silent).mp hs
      simp only [terminates, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨this.1, this.2, id⟩)
    (fun t ht htd => .inr ((mem_deletionOrder g silent).mpr (by simp [terminates, ht, htd])))
    (deletionOrder_pairwise g silent) (deletionOrder_nodup g silent)
  refine ⟨h.1, fun r hr hrt => h.2.1 r hr id (fun hm => by
      rw [(mem_deletionOrder g silent).mp hm] at hrt; cases hrt),
    fun p hp => h.2.2.1 p (.inr ((mem_deletionOrder g silent).mpr hp)), h.2.2.2⟩

omit [HasTy Φ (Ty α)] in
/-- After deletion the diverging rows still form a closed silent component. -/
theorem deleted_closed (hF : SilentFwd g R silent) :
    ClosedSilent (g.inlineRowsAll (deletionOrder g silent)) (diverges g silent) := by
  have hC := diverges_closed' hF
  have hb : ∀ c, diverges g silent c = true → (g.inlineRowsAll (deletionOrder g silent)).block c = g.block c :=
    fun c hc => (deletion_invariant hF).2.1 c (diverges_silent' g silent hc) (by simp [terminates, hc])
  exact ⟨fun c hc => by rw [hb c hc]; exact hC.silent c hc, fun c hc => by rw [hb c hc]; exact hC.closed c hc⟩

end Step

section Collapse

variable {Φ : Type} {n exits : Nat}

theorem targets_br_val {m : Nat} {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ m} {t : Fin n}
    (h : t ∈ targets (.br i a : Flat Φ (n + exits) m)) : i.val = t.val := by
  simp only [targets] at h
  induction i using Fin.addCases with
  | left i => simp only [Fin.addCases_left, List.mem_singleton] at h; subst h; rfl
  | right i => simp at h

/-- Targets after the collapse: kept targets outside `C`, or `spin`. -/
theorem targets_collapse (inC : Fin n → Bool) (spin : Fin n) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m) (t : Fin n), t ∈ targets (f.collapse inC id spin) →
      (t ∈ targets f ∧ inC t = false) ∨ t = spin
  | _, .br i a, t, h => by
    by_cases hi : i.val < n
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.castAdd exits j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hj : (⟨(Fin.castAdd exits j).val, hi⟩ : Fin n) = j := Fin.ext rfl
      by_cases hc : inC j = true
      · simp only [Flat.collapse, hi, hj, hc, ↓reduceDIte, ↓reduceIte, targets] at h
        exact .inr (by simpa using h)
      · simp only [Bool.not_eq_true] at hc
        simp only [Flat.collapse, hi, hj, hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, id, targets] at h
        simp only [Fin.addCases_left, List.mem_singleton] at h
        subst h
        exact .inl ⟨by simp [targets], hc⟩
    · simp only [Flat.collapse, hi, ↓reduceDIte] at h
      have := targets_br_val h
      simp only at this
      omega
  | _, .let₁ _ b, t, h => targets_collapse inC spin b t h
  | _, .let₂ _ b, t, h => targets_collapse inC spin b t h
  | _, .case _ l r, t, h => by
    simp only [Flat.collapse, targets, List.mem_append] at h ⊢
    rcases h with h | h
    · rcases targets_collapse inC spin l t h with ⟨h₁, h₂⟩ | h₁
      · exact .inl ⟨.inl h₁, h₂⟩
      · exact .inr h₁
    · rcases targets_collapse inC spin r t h with ⟨h₁, h₂⟩ | h₁
      · exact .inl ⟨.inr h₁, h₂⟩
      · exact .inr h₁

theorem opFree_collapse (inC : Fin n → Bool) (spin : Fin n) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.opFree f = true → Flat.opFree (f.collapse inC id spin) = true
  | _, .br i a, h => by
    unfold Flat.collapse
    split
    · split
      · simp only [Flat.opFree, Bool.and_eq_true] at h ⊢; exact ⟨h, rfl⟩
      · exact h
    · exact h
  | _, .let₁ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.collapse, Flat.opFree, h.1, opFree_collapse inC spin b h.2]
  | _, .let₂ a b, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.collapse, Flat.opFree, h.1, opFree_collapse inC spin b h.2]
  | _, .case e l r, h => by
    simp only [Flat.opFree, Bool.and_eq_true] at h
    simp [Flat.collapse, Flat.opFree, h.1.1, opFree_collapse inC spin l h.1.2, opFree_collapse inC spin r h.2]

/-- **One-request blocks survive the collapse.** -/
theorem oneRequestBlock_collapse (inC : Fin n → Bool) (spin : Fin n) {m : Nat} (f : Flat Φ (n + exits) m)
    (h : oneRequestBlock f = true) : oneRequestBlock (f.collapse inC id spin) = true := by
  match f, h with
  | .let₁ (.op g x) k, h =>
    simp only [oneRequestBlock, Bool.and_eq_true] at h
    simp [Flat.collapse, oneRequestBlock, h.1, opFree_collapse inC spin k h.2]

end Collapse

section Redirect

variable {Φ : Type} {n exits : Nat}

/-- Inlining commutes with substituting the captured variables. -/
theorem inlineRow_bsubst (j : Fin n) (K : Flat Φ (n + exits) 1) :
    ∀ {m k : Nat} (σ : Fin m → LetCase.LocallyNameless.Tm Empty Φ k) (f : Flat Φ (n + exits) m),
      Flat.inlineRow j K (f.bsubst σ) = (Flat.inlineRow j K f).bsubst σ
  | _, _, σ, .br i a => by
    by_cases h : i.val = j.val
    · simp only [Flat.bsubst, Flat.inlineRow, h, ↓reduceIte]
      rw [Flat.bsubst_comp']
      rfl
    · simp [Flat.bsubst, Flat.inlineRow, h]
  | _, _, σ, .let₁ a b => by simp only [Flat.bsubst, Flat.inlineRow, inlineRow_bsubst j K _ b]
  | _, _, σ, .let₂ a b => by simp only [Flat.bsubst, Flat.inlineRow, inlineRow_bsubst j K _ b]
  | _, _, σ, .case e l r => by
    simp only [Flat.bsubst, Flat.inlineRow, inlineRow_bsubst j K _ l, inlineRow_bsubst j K _ r]

theorem redirect_none : ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.redirect (fun _ => none) f = f
  | _, .br i a => by simp [Flat.redirect]
  | _, .let₁ a b => by simp only [Flat.redirect, redirect_none b]
  | _, .let₂ a b => by simp only [Flat.redirect, redirect_none b]
  | _, .case e l r => by simp only [Flat.redirect, redirect_none l, redirect_none r]

/-- **One inlining step on redirected code**: it adds `j ↦ K` to the table and
inlines `j` into the table's codes. -/
theorem redirect_inlineRow (F : Fin n → Option (Flat Φ (n + exits) 1)) (j : Fin n) (K : Flat Φ (n + exits) 1)
    (hj : F j = none) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), Flat.inlineRow j K (Flat.redirect F f) =
      Flat.redirect (fun r => if r = j then some K else (F r).map (Flat.inlineRow j K)) f
  | _, .br i a => by
    by_cases hi : i.val < n
    · cases hF : F ⟨i.val, hi⟩ with
      | none =>
        by_cases hij : i.val = j.val
        · simp [Flat.redirect, hj, Flat.inlineRow, hij]
        · have e : (⟨i.val, hi⟩ : Fin n) ≠ j := fun e => hij (congrArg Fin.val e)
          simp [Flat.redirect, hi, hF, Flat.inlineRow, hij, e]
      | some c =>
        have e : (⟨i.val, hi⟩ : Fin n) ≠ j := fun e => by rw [e, hj] at hF; cases hF
        simp [Flat.redirect, hi, hF, Flat.inlineRow, e, inlineRow_bsubst]
    · have hij : i.val ≠ j.val := by omega
      simp [Flat.redirect, hi, Flat.inlineRow, hij]
  | _, .let₁ a b => by simp only [Flat.redirect, Flat.inlineRow, redirect_inlineRow F j K hj b]
  | _, .let₂ a b => by simp only [Flat.redirect, Flat.inlineRow, redirect_inlineRow F j K hj b]
  | _, .case e l r => by
    simp only [Flat.redirect, Flat.inlineRow, redirect_inlineRow F j K hj l, redirect_inlineRow F j K hj r]

/-- **The redirect invariant** along an inlining sequence: every block and the
entry are the original code, redirected through the current codes of the
processed rows. -/
theorem redirect_along (g : FiniteCFG Φ n exits 0) :
    ∀ (L D : List (Fin n)) (gc : FiniteCFG Φ n exits 0), NoSelfAlong gc L → (∀ j ∈ L, j ∉ D) → L.Nodup →
      gc.entry = Flat.redirect (fun r => if r ∈ D then some (gc.block r) else none) g.entry →
      (∀ k, gc.block k = Flat.redirect (fun r => if r ∈ D then some (gc.block r) else none) (g.block k)) →
      (gc.inlineRowsAll L).entry =
          Flat.redirect (fun r => if r ∈ D ++ L then some ((gc.inlineRowsAll L).block r) else none) g.entry ∧
        ∀ k, (gc.inlineRowsAll L).block k =
          Flat.redirect (fun r => if r ∈ D ++ L then some ((gc.inlineRowsAll L).block r) else none) (g.block k)
  | [], D, gc, _, _, _, he, hb => by
    simp only [FiniteCFG.inlineRowsAll, List.append_nil]
    exact ⟨he, hb⟩
  | j :: L, D, gc, hns, hdis, hnd, he, hb => by
    obtain ⟨hself, hns'⟩ := hns
    have hjD : j ∉ D := hdis j (by simp)
    have hndc := List.nodup_cons.mp hnd
    have hjF : (fun r => if r ∈ D then some (gc.block r) else none) j = none := by simp [hjD]
    have key : (fun r => if r = j then some (gc.block j) else
        ((fun r => if r ∈ D then some (gc.block r) else none) r).map (Flat.inlineRow j (gc.block j))) =
        fun r => if r ∈ D ++ [j] then some ((gc.inlineRowAll j).block r) else none := by
      funext r
      by_cases hr : r = j
      · subst hr
        simp [hjD, FiniteCFG.inlineRowAll, inlineRow_noTarget' _ _ _ hself]
      · by_cases hrD : r ∈ D
        · simp [hr, hrD, FiniteCFG.inlineRowAll]
        · simp [hr, hrD]
    have h := redirect_along g L (D ++ [j]) (gc.inlineRowAll j) hns'
      (fun x hx => by
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hdis x (by simp [hx]), fun e => hndc.1 (e ▸ hx)⟩)
      hndc.2
      (by
        show Flat.inlineRow j (gc.block j) gc.entry = _
        rw [he, redirect_inlineRow _ j _ hjF]
        exact congrArg (fun F => Flat.redirect F g.entry) key)
      (fun k => by
        show Flat.inlineRow j (gc.block j) (gc.block k) = _
        rw [hb k, redirect_inlineRow _ j _ hjF]
        exact congrArg (fun F => Flat.redirect F (g.block k)) key)
    rw [List.append_assoc, List.singleton_append] at h
    exact h

theorem targets_redirect (F : Fin n → Option (Flat Φ (n + exits) 1)) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m) (t : Fin n), t ∈ targets (Flat.redirect F f) →
      (t ∈ targets f ∧ F t = none) ∨ ∃ r c, r ∈ targets f ∧ F r = some c ∧ t ∈ targets c
  | _, .br i a, t, h => by
    by_cases hi : i.val < n
    · have hmem : ∀ (i' : Fin (n + exits)) (hi' : i'.val < n),
          (⟨i'.val, hi'⟩ : Fin n) ∈ targets (.br i' a : Flat Φ (n + exits) _) := by
        intro i' hi'
        induction i' using Fin.addCases with
        | left k => simp [targets]
        | right k => exact absurd hi' (by simp)
      cases hF : F ⟨i.val, hi⟩ with
      | none =>
        simp only [Flat.redirect, hi, hF, ↓reduceDIte] at h
        have e : (⟨i.val, hi⟩ : Fin n) = t := Fin.ext (targets_br_val h)
        exact .inl ⟨h, e ▸ hF⟩
      | some c =>
        simp only [Flat.redirect, hi, hF, ↓reduceDIte, targets, targets_bsubst'] at h
        exact .inr ⟨_, c, hmem i hi, hF, h⟩
    · simp only [Flat.redirect, hi, ↓reduceDIte] at h
      have := targets_br_val h
      omega
  | _, .let₁ _ b, t, h => targets_redirect F b t h
  | _, .let₂ _ b, t, h => targets_redirect F b t h
  | _, .case _ l r, t, h => by
    simp only [Flat.redirect, targets, List.mem_append] at h
    rcases h with h | h
    · rcases targets_redirect F l t h with ⟨h₁, h₂⟩ | ⟨r', c, h₁, h₂, h₃⟩
      · exact .inl ⟨by simp [targets, h₁], h₂⟩
      · exact .inr ⟨r', c, by simp [targets, h₁], h₂, h₃⟩
    · rcases targets_redirect F r t h with ⟨h₁, h₂⟩ | ⟨r', c, h₁, h₂, h₃⟩
      · exact .inl ⟨by simp [targets, h₁], h₂⟩
      · exact .inr ⟨r', c, by simp [targets, h₁], h₂, h₃⟩

end Redirect

section Final

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α} {silent : Fin n → Bool}

/-- **The classifier's normal form is derivably equivalent to the graph.** -/
theorem classified_equiv (w : Witness g BoundCtx.nil R D) (hF : SilentFwd g R silent) {spin : Fin n}
    (hs : diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.classified silent spin) R) (packedExitType (List.ofFn D)) :=
  (inlineRowsAll_equiv' w _ (deletion_invariant hF).1).trans
    (collapseSelf_equiv' (w.inlineRowsAll _) (deleted_closed hF) hs (hF.unit spin (diverges_silent' g silent hs)))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **The deleted graph, exactly**: its entry and every block are the original
code with each jump into a terminating row `r` replaced by `r`'s final code. -/
theorem deleted_redirect (hF : SilentFwd g R silent) :
    (g.deleted silent).entry = Flat.redirect (deletedCode g silent) g.entry ∧
      ∀ k, (g.deleted silent).block k = Flat.redirect (deletedCode g silent) (g.block k) := by
  have h := redirect_along g (deletionOrder g silent) [] g (deletion_invariant hF).1 (by simp)
    (deletionOrder_nodup g silent) (by simp [redirect_none]) (fun k => by simp [redirect_none])
  have e : (fun r => if r ∈ [] ++ deletionOrder g silent then
      some ((g.inlineRowsAll (deletionOrder g silent)).block r) else none) = deletedCode g silent := by
    funext r
    simp [deletedCode, mem_deletionOrder, FiniteCFG.deleted]
  rw [e] at h
  exact h

omit [HasTy Φ (Ty α)] in
theorem diverges_prev {r s : Fin n} (h : fwdNext g silent r = some s) (hs : diverges g silent s = true) :
    diverges g silent r = true := by
  have hr := (fwdNext_silent' g silent h).1
  have hsn : (iterNext g silent s n).isSome := by
    simp only [diverges, Bool.and_eq_true] at hs
    exact hs.2
  have e : iterNext g silent r (n + 1) = iterNext g silent s n := by
    rw [Nat.add_comm, iterNext_add']
    simp [iterNext, h]
  have h1 : (iterNext g silent r (n + 1)).isSome := e ▸ hsn
  simp only [iterNext] at h1
  simp only [diverges, hr, Bool.true_and]
  cases hk : iterNext g silent r n with
  | none => rw [hk] at h1; cases h1
  | some _ => rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Terminating rows end at a visible row or an ordered exit**: the final
code of a terminating row jumps to no silent row. -/
theorem deleted_terminating_targets (hF : SilentFwd g R silent) :
    ∀ (k : Nat) (r : Fin n), termRank g silent r = k → terminates g silent r = true →
      ∀ t ∈ targets ((g.deleted silent).block r), silent t = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hk hr t ht
    have hrs : silent r = true ∧ diverges g silent r = false := by
      simpa [terminates] using hr
    obtain ⟨i, a, hb, _⟩ := hF.fwd r hrs.1
    rw [(deleted_redirect hF).2 r, hb] at ht
    rcases targets_redirect _ _ t ht with ⟨h₁, h₂⟩ | ⟨s, c, h₁, h₂, h₃⟩
    · by_contra hst
      simp only [Bool.not_eq_false] at hst
      have hnext := fwdNext_of_target hF hrs.1 hst (hb ▸ h₁)
      have hnt : terminates g silent t = false := by
        simp only [deletedCode] at h₂
        split at h₂
        · cases h₂
        · rename_i hnt'
          simpa using hnt'
      have hdt : diverges g silent t = true := by simpa [terminates, hst] using hnt
      have := diverges_prev hnext hdt
      rw [hrs.2] at this; cases this
    · simp only [deletedCode] at h₂
      split at h₂
      · rename_i hts
        cases h₂
        have hss : silent s = true ∧ diverges g silent s = false := by simpa [terminates] using hts
        have hnext := fwdNext_of_target hF hrs.1 hss.1 (hb ▸ h₁)
        have := termRank_next g silent hnext hss.2
        exact ih _ (by omega) s rfl hts t h₃
      · cases h₂

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Exact destinations**: the normal form's entry and visible blocks jump
only to visible rows or to the canonical spin. -/
theorem classified_targets (hF : SilentFwd g R silent) (spin : Fin n) :
    (∀ t ∈ targets (g.classified silent spin).entry, silent t = false ∨ t = spin) ∧
    ∀ k, silent k = false → ∀ t ∈ targets ((g.classified silent spin).block k), silent t = false ∨ t = spin := by
  have inv := deletion_invariant hF
  have key : ∀ {f : Flat Φ (n + exits) 1}, (∀ p, terminates g silent p = true → p ∉ targets f) →
      ∀ t ∈ targets (f.collapse (diverges g silent) id spin), silent t = false ∨ t = spin := by
    intro f hdead t ht
    rcases targets_collapse _ spin f t ht with ⟨h₁, h₂⟩ | h₁
    · by_cases hst : silent t = true
      · exact absurd h₁ (hdead t (by simp [terminates, hst, h₂]))
      · exact .inl (by simpa using hst)
    · exact .inr h₁
  have keyE : ∀ {f : Flat Φ (n + exits) 0}, (∀ p, terminates g silent p = true → p ∉ targets f) →
      ∀ t ∈ targets (f.collapse (diverges g silent) id spin), silent t = false ∨ t = spin := by
    intro f hdead t ht
    rcases targets_collapse _ spin f t ht with ⟨h₁, h₂⟩ | h₁
    · by_cases hst : silent t = true
      · exact absurd h₁ (hdead t (by simp [terminates, hst, h₂]))
      · exact .inl (by simpa using hst)
    · exact .inr h₁
  refine ⟨keyE fun p hp => (inv.2.2.1 p hp).1, fun k hk => ?_⟩
  have hdk : diverges g silent k = false := by simp [diverges, hk]
  simp only [FiniteCFG.classified, FiniteCFG.deleted, FiniteCFG.collapseSelf, hdk, Bool.false_eq_true, ↓reduceIte]
  exact key fun p hp => (inv.2.2.1 p hp).2 k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- **Visible one-request blocks stay one-request.** -/
theorem classified_oneRequest (hF : SilentFwd g R silent) (spin : Fin n) {k : Fin n} (hk : silent k = false)
    (h : oneRequestBlock (g.block k) = true) : oneRequestBlock ((g.classified silent spin).block k) = true := by
  have hdk : diverges g silent k = false := by simp [diverges, hk]
  simp only [FiniteCFG.classified, FiniteCFG.deleted, FiniteCFG.collapseSelf, hdk, Bool.false_eq_true, ↓reduceIte]
  exact oneRequestBlock_collapse _ spin _ ((deletion_invariant hF).2.2.2 k h)

end Final

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
