module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Prune.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Delete.Thms

/-! # Proofs: pruning a classified graph to its retained rows -/

public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

section Generic

variable {Φ : Type} {n exits : Nat} (keep : Fin n → Bool)

/-- Reindexing restricted code back along the embedding recovers it. -/
theorem reindex_restrictFlat : ∀ {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true),
    (restrictFlat keep f h).reindex (keptEmb keep) = f
  | _, .br i a, h => by
    by_cases hi : i.val < n
    · simp only [restrictFlat, hi, ↓reduceDIte, Flat.reindex, reindexLabel, Fin.val_castAdd,
        Fin.is_lt, Fin.eta, keptEmb_keptIdx]
      congr 1
    · have hn : ¬ ((keptRows keep).length + (i.val - n) < (keptRows keep).length) := by omega
      simp only [restrictFlat, hi, ↓reduceDIte, Flat.reindex, reindexLabel, Fin.val_natAdd, hn]
      congr 1
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
  | _, .let₁ a b, h => congrArg (Flat.let₁ a) (reindex_restrictFlat b h)
  | _, .let₂ a b, h => congrArg (Flat.let₂ a) (reindex_restrictFlat b h)
  | _, .case e l r, h => by
    simp only [restrictFlat, Flat.reindex]
    rw [reindex_restrictFlat l, reindex_restrictFlat r]

theorem opFree_restrictFlat : ∀ {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true),
    Flat.opFree (restrictFlat keep f h) = Flat.opFree f
  | _, .br i a, h => by
    by_cases hi : i.val < n
    · simp [restrictFlat, hi, Flat.opFree]
    · simp [restrictFlat, hi, Flat.opFree]
  | _, .let₁ a b, h => by
    have e := opFree_restrictFlat b h
    simp only [restrictFlat, Flat.opFree] at e ⊢
    rw [e]
  | _, .let₂ a b, h => by
    have e := opFree_restrictFlat b h
    simp only [restrictFlat, Flat.opFree] at e ⊢
    rw [e]
  | _, .case e l r, h => by
    have e₁ := opFree_restrictFlat l fun t ht => h t (List.mem_append_left _ ht)
    have e₂ := opFree_restrictFlat r fun t ht => h t (List.mem_append_right _ ht)
    simp only [restrictFlat, Flat.opFree] at e₁ e₂ ⊢
    rw [e₁, e₂]

theorem oneRequestBlock_restrictFlat {m : Nat} (f : Flat Φ (n + exits) m) (h : ∀ t ∈ targets f, keep t = true)
    (hf : oneRequestBlock f = true) : oneRequestBlock (restrictFlat keep f h) = true := by
  match f, h, hf with
  | .let₁ (.op g x) k, h, hf =>
    simp only [oneRequestBlock, Bool.and_eq_true] at hf
    simp only [restrictFlat, oneRequestBlock, Bool.and_eq_true]
    exact ⟨hf.1, (opFree_restrictFlat keep k h).trans hf.2⟩

/-- Restricting a jump to a retained row. -/
theorem restrictFlat_local {m : Nat} (f : Flat Φ (n + exits) m) {t : Fin n} {a : LetCase.LocallyNameless.Tm Empty Φ m}
    (hf : f = .br (Fin.castAdd exits t) a) (h : ∀ t ∈ targets f, keep t = true) (ht : keep t = true) :
    restrictFlat keep f h = .br (Fin.castAdd exits (keptIdx keep t ht)) a := by
  subst hf
  simp [restrictFlat]

end Generic

section Classified

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {silent : Fin n → Bool} {spin : Fin n}

omit [HasTy Φ (Ty α)] in
theorem val_of_mem_targets_br {m : Nat} {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ m} {t : Fin n}
    (h : t ∈ targets (.br i a : Flat Φ (n + exits) m)) : i.val = t.val := by
  simp only [targets] at h
  induction i using Fin.addCases with
  | left i => simp only [Fin.addCases_left, List.mem_singleton] at h; subst h; rfl
  | right i => simp at h

omit [HasTy Φ (Ty α)] in
/-- Targets after the collapse, recording why `spin` appears. -/
theorem targets_collapse_why (inC : Fin n → Bool) (sp : Fin n) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m) (t : Fin n), t ∈ targets (f.collapse inC id sp) →
      (t ∈ targets f ∧ inC t = false) ∨ (t = sp ∧ ∃ c ∈ targets f, inC c = true)
  | _, .br i a, t, h => by
    by_cases hi : i.val < n
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.castAdd exits j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hj : (⟨(Fin.castAdd exits j).val, hi⟩ : Fin n) = j := Fin.ext rfl
      have hmem : j ∈ targets (.br (Fin.castAdd exits j) a : Flat Φ (n + exits) _) := by simp [targets]
      by_cases hc : inC j = true
      · simp only [Flat.collapse, hi, hj, hc, ↓reduceDIte, ↓reduceIte, targets] at h
        exact .inr ⟨by simpa using h, j, hmem, hc⟩
      · simp only [Bool.not_eq_true] at hc
        simp only [Flat.collapse, hi, hj, hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, id] at h
        have e : t = j := by simpa [targets] using h
        subst e
        exact .inl ⟨hmem, hc⟩
    · simp only [Flat.collapse, hi, ↓reduceDIte] at h
      have := val_of_mem_targets_br h
      simp only at this
      omega
  | _, .let₁ _ b, t, h => targets_collapse_why inC sp b t h
  | _, .let₂ _ b, t, h => targets_collapse_why inC sp b t h
  | _, .case _ l r, t, h => by
    simp only [Flat.collapse, targets, List.mem_append] at h
    rcases h with h | h
    · rcases targets_collapse_why inC sp l t h with ⟨h₁, h₂⟩ | ⟨h₁, c, hc, h₂⟩
      · exact .inl ⟨by simp [targets, h₁], h₂⟩
      · exact .inr ⟨h₁, c, by simp [targets, hc], h₂⟩
    · rcases targets_collapse_why inC sp r t h with ⟨h₁, h₂⟩ | ⟨h₁, c, hc, h₂⟩
      · exact .inl ⟨by simp [targets, h₁], h₂⟩
      · exact .inr ⟨h₁, c, by simp [targets, hc], h₂⟩

omit [HasTy Φ (Ty α)] in
theorem keep_collapsed (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true)
    {m : Nat} {f : Flat Φ (n + exits) m} (hdead : ∀ p, terminates g silent p = true → p ∉ targets f) :
    ∀ t ∈ targets (f.collapse (diverges g silent) id spin), retained g silent spin t = true := by
  intro t ht
  rcases targets_collapse_why _ spin f t ht with ⟨h₁, h₂⟩ | ⟨rfl, c, -, hc⟩
  · by_cases hs : silent t = true
    · exact absurd h₁ (hdead t (by simp [terminates, hs, h₂]))
    · simp [retained, hs]
  · simp [retained, hspin c hc]

omit [HasTy Φ (Ty α)] in
/-- **The classified entry jumps only to retained rows.** -/
theorem classified_keep_entry (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    ∀ t ∈ targets (g.classified silent spin).entry, retained g silent spin t = true :=
  keep_collapsed hspin fun p hp => ((deletion_invariant' hF).2.2.1 p hp).1

omit [HasTy Φ (Ty α)] in
/-- **Retained classified blocks jump only to retained rows.** -/
theorem classified_keep_block (hF : SilentFwd g R silent)
    (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) (k : Fin n)
    (hk : retained g silent spin k = true) :
    ∀ t ∈ targets ((g.classified silent spin).block k), retained g silent spin t = true := by
  by_cases hsk : silent k = true
  · have hks : k = spin ∧ diverges g silent spin = true := by simpa [retained, hsk] using hk
    obtain ⟨rfl, hd⟩ := hks
    simp only [FiniteCFG.classified, FiniteCFG.collapseSelf, hd, ↓reduceIte, targets, Fin.addCases_left,
      List.mem_singleton]
    rintro t rfl
    simp [retained, hd]
  · have hdk : diverges g silent k = false := by simp [diverges, hsk]
    simp only [FiniteCFG.classified, FiniteCFG.collapseSelf, hdk, Bool.false_eq_true, ↓reduceIte]
    exact keep_collapsed hspin fun p hp => ((deletion_invariant' hF).2.2.1 p hp).2 k

omit [HasTy Φ (Ty α)] in
/-- With no diverging row, the classification is the deletion. -/
theorem classified_eq_deleted (h : ∀ c, diverges g silent c = false) :
    g.classified silent spin = g.deleted silent := by
  show (⟨_, _⟩ : FiniteCFG Φ n exits 0) = ⟨(g.deleted silent).entry, (g.deleted silent).block⟩
  congr 1
  · exact collapse_of_noTarget' _ spin _ fun t _ => h t
  · funext k
    simp only [h k, Bool.false_eq_true, ↓reduceIte]
    exact collapse_of_noTarget' _ spin _ fun t _ => h t

omit [HasTy Φ (Ty α)] in
/-- A visible entry jump survives the classification. -/
theorem classified_entry_visible {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hF : SilentFwd g R silent) (hentry : g.entry = .br i a) (hi : i.val < n) (hv : silent ⟨i.val, hi⟩ = false) :
    (g.classified silent spin).entry = .br i a := by
  have hd : (g.deleted silent).entry = .br i a := by
    rw [(deleted_redirect' hF).1, hentry]
    have hc : deletedCode g silent ⟨i.val, hi⟩ = none := by simp [deletedCode, terminates, hv]
    simp [Flat.redirect, hi, hc]
  have hdiv : diverges g silent ⟨i.val, hi⟩ = false := by simp [diverges, hv]
  simp only [FiniteCFG.classified, FiniteCFG.collapseSelf, hd, Flat.collapse, hi, ↓reduceDIte, hdiv,
    Bool.false_eq_true, ↓reduceIte, id]
  congr 1

end Classified

section Equiv

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α}

/-- **Pruning is a LetIter derivation**: the dead-row extension theorem
along the pure inclusion of retained rows. -/
theorem prune_equiv (w : Witness g BoundCtx.nil R D) (keep : Fin n → Bool)
    (hE : ∀ t ∈ targets g.entry, keep t = true)
    (hB : ∀ k, ∀ t ∈ targets (g.block (keptEmb keep k)), keep t = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.prune keep hE hB) fun k => R (keptEmb keep k)) (packedExitType (List.ofFn D)) :=
  (embed_equiv' (keptEmb keep) (fun _ => rfl) (w.prune keep hE hB) w
    (fun _ => (reindex_restrictFlat keep _ _).symm) (reindex_restrictFlat keep _ _).symm).symm

/-- **Classification with the spin only when needed.** If some row diverges,
the chosen `spin` must diverge; otherwise the classification is the
deletion. -/
theorem classified_equiv_any (w : Witness g BoundCtx.nil R D) {silent : Fin n → Bool} (hF : SilentFwd g R silent)
    {spin : Fin n} (hspin : ∀ c, diverges g silent c = true → diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.classified silent spin) R) (packedExitType (List.ofFn D)) := by
  by_cases hs : diverges g silent spin = true
  · exact classified_equiv' w hF hs
  · have h : ∀ c, diverges g silent c = false := fun c => by
      cases hc : diverges g silent c
      · rfl
      · exact absurd (hspin c hc) hs
    rw [classified_eq_deleted h]
    exact deleted_equiv' w hF

end Equiv

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
