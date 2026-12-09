module

public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Classify.Defs
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.Collapse.Thms
public import Mathlib.Data.Fintype.Pigeonhole

/-! # Proofs: classifying silent forwarding rows -/

@[expose] public section

namespace Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase

section Solver

variable {Φ : Type} {n exits : Nat} (g : FiniteCFG Φ n exits 0) (silent : Fin n → Bool)

theorem fwdNext_silent {s t : Fin n} (h : fwdNext g silent s = some t) : silent s = true ∧ silent t = true := by
  unfold fwdNext at h
  split at h
  · rename_i hs
    refine ⟨hs, ?_⟩
    split at h
    · split at h
      · split at h
        · rename_i ht; cases h; exact ht
        · cases h
      · cases h
    · cases h
  · cases h

theorem iterNext_add (s : Fin n) (a : Nat) :
    ∀ b, iterNext g silent s (a + b) = (iterNext g silent s a).bind fun x => iterNext g silent x b
  | 0 => by simp [iterNext]
  | b + 1 => by
    rw [← Nat.add_assoc, iterNext, iterNext_add s a b, Option.bind_assoc]
    rfl

theorem iterNext_prefix (s : Fin n) : ∀ {k m : Nat}, k ≤ m → (iterNext g silent s m).isSome →
    (iterNext g silent s k).isSome
  | k, m, hkm, h => by
    induction m with
    | zero => rw [Nat.le_zero.mp hkm]; rfl
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hkm with hlt | heq
      · apply ih (Nat.le_of_lt_succ hlt)
        simp only [iterNext] at h
        cases hm : iterNext g silent s m with
        | none => rw [hm] at h; simp at h
        | some _ => rfl
      · rw [heq]; exact h

/-- **Finite functional graphs**: if `n` forwards from `s` still reach a
silent row, every number of forwards does. The `n + 1` rows visited repeat
on `n` rows, so the forwarding cycles. -/
theorem iterNext_forever (s : Fin n) (h : (iterNext g silent s n).isSome) :
    ∀ m, (iterNext g silent s m).isSome := by
  have hpre : ∀ k : Fin (n + 1), iterNext g silent s k = some ((iterNext g silent s k).getD s) := fun k => by
    have := iterNext_prefix g silent s (Nat.le_of_lt_succ k.isLt) h
    cases e : iterNext g silent s k with
    | none => rw [e] at this; simp at this
    | some x => rfl
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (n + 1) => (iterNext g silent s k).getD s) (by simp)
  have key : ∀ {i j : Fin (n + 1)}, i.val < j.val →
      (iterNext g silent s i).getD s = (iterNext g silent s j).getD s → ∀ m, (iterNext g silent s m).isSome := by
    intro i j hij hf m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m ≤ n
      · exact iterNext_prefix g silent s hm h
      · have hjm : j.val ≤ m := by omega
        have e₁ : iterNext g silent s m = (iterNext g silent s j).bind fun x => iterNext g silent x (m - j.val) := by
          rw [← iterNext_add]; congr 1; omega
        have e₂ : iterNext g silent s (i.val + (m - j.val)) =
            (iterNext g silent s i).bind fun x => iterNext g silent x (m - j.val) := iterNext_add g silent s _ _
        rw [e₁, hpre j, ← hf, ← hpre i, ← e₂]
        exact ih _ (by omega)
  rcases Nat.lt_or_gt_of_ne (fun e => hxy (Fin.ext e)) with hl | hl
  · exact key hl hf
  · exact key hl hf.symm

theorem diverges_silent {s : Fin n} (h : diverges g silent s = true) : silent s = true := by
  simp only [diverges, Bool.and_eq_true] at h; exact h.1

/-- **The diverging rows are closed under forwarding.** -/
theorem diverges_next {s t : Fin n} (h : diverges g silent s = true) (hst : fwdNext g silent s = some t) :
    diverges g silent t = true := by
  simp only [diverges, Bool.and_eq_true] at h ⊢
  refine ⟨(fwdNext_silent g silent hst).2, ?_⟩
  have e : iterNext g silent s (1 + n) = iterNext g silent t n := by
    rw [iterNext_add]
    simp [iterNext, hst]
  rw [← e]
  exact iterNext_forever g silent s h.2 _

/-- A diverging row forwards to a silent row. -/
theorem diverges_fwd {s : Fin n} (h : diverges g silent s = true) : ∃ t, fwdNext g silent s = some t := by
  simp only [diverges, Bool.and_eq_true] at h
  have h1 := iterNext_prefix g silent s (k := 1) (by have := s.isLt; omega) h.2
  simp only [iterNext, Option.bind_some] at h1
  exact Option.isSome_iff_exists.mp h1

end Solver

section Interface

variable {α Φ : Type} [HasTy Φ (Ty α)] {n exits : Nat} {g : FiniteCFG Φ n exits 0} {R : Fin n → Ty α}
  {silent : Fin n → Bool}

omit [HasTy Φ (Ty α)] in
theorem fwdNext_of_br {s : Fin n} {i : Fin (n + exits)} {a : LetCase.LocallyNameless.Tm Empty Φ 1}
    (hs : silent s = true) (hb : g.block s = .br i a) {t : Fin n} (ht : fwdNext g silent s = some t) :
    i.val = t.val := by
  unfold fwdNext at ht
  simp only [hs, ↓reduceIte, hb] at ht
  simp only [Flat.fwdLabel] at ht
  split at ht
  · split at ht
    · cases ht; rfl
    · cases ht
  · cases ht

omit [HasTy Φ (Ty α)] in
/-- **The diverging rows form a closed silent component** (#8146). -/
theorem diverges_closed (hF : SilentFwd g R silent) : ClosedSilent g (diverges g silent) where
  silent c hc := by
    obtain ⟨i, a, hb, ha⟩ := hF.fwd c (diverges_silent g silent hc)
    rw [hb]; exact ha
  closed c hc := by
    obtain ⟨i, a, hb, _⟩ := hF.fwd c (diverges_silent g silent hc)
    obtain ⟨t, ht⟩ := diverges_fwd g silent hc
    have hit := fwdNext_of_br (diverges_silent g silent hc) hb ht
    rw [hb]
    simp only [Flat.intoC, hit, t.isLt, ↓reduceDIte]
    exact diverges_next g silent hc ht

omit [HasTy Φ (Ty α)] in
/-- **A terminating silent row does not jump to itself** (#8140's side condition). -/
theorem terminating_noSelf (hF : SilentFwd g R silent) {s : Fin n} (hs : silent s = true)
    (hd : diverges g silent s = false) : s ∉ targets (g.block s) := by
  obtain ⟨i, a, hb, _⟩ := hF.fwd s hs
  rw [hb]
  intro hmem
  have hi : i.val = s.val := by
    simp only [targets] at hmem
    induction i using Fin.addCases with
    | left i => simp only [Fin.addCases_left, List.mem_singleton] at hmem; subst hmem; rfl
    | right i => simp at hmem
  have hself : fwdNext g silent s = some s := by
    unfold fwdNext
    simp only [hs, ↓reduceIte, hb]
    simp [Flat.fwdLabel, hi, hs]
  have hall : ∀ k, iterNext g silent s k = some s := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => simp [iterNext, ih, hself]
  simp [diverges, hs, hall] at hd

end Interface

section Exact

variable {Φ : Type} {n exits : Nat}

/-- **The collapse redirects exactly the jumps into `C`**: code with no
target in `C` is unchanged. -/
theorem collapse_of_noTarget (inC : Fin n → Bool) (spin : Fin n) :
    ∀ {m : Nat} (f : Flat Φ (n + exits) m), (∀ t ∈ targets f, inC t = false) → f.collapse inC id spin = f
  | _, .br i a, h => by
    by_cases hi : i.val < n
    · obtain ⟨j, rfl⟩ : ∃ j : Fin n, i = Fin.castAdd exits j := ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      have hc : inC j = false := h j (by simp [targets])
      have hj : (⟨(Fin.castAdd exits j).val, hi⟩ : Fin n) = j := Fin.ext rfl
      simp only [Flat.collapse, hi, hj, hc, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, id]
    · simp only [Flat.collapse, hi, ↓reduceDIte]
      congr 1
      exact Fin.ext (by simp; omega)
  | _, .let₁ a b, h => by simp only [Flat.collapse, collapse_of_noTarget inC spin b h]
  | _, .let₂ a b, h => by simp only [Flat.collapse, collapse_of_noTarget inC spin b h]
  | _, .case e l r, h => by
    simp only [targets, List.mem_append] at h
    simp only [Flat.collapse, collapse_of_noTarget inC spin l (fun t ht => h t (.inl ht)),
      collapse_of_noTarget inC spin r (fun t ht => h t (.inr ht))]

end Exact

section Compile

open LambdaSSA.Region (packedExitType)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n exits : Nat} {g : FiniteCFG Φ n exits 0}
  {R : Fin n → Ty α} {D : Fin exits → Ty α}

/-- **The in-place collapse of a closed silent component** (#8146 with `τ = id`). -/
theorem collapseSelf_equiv (w : Witness g BoundCtx.nil R D) {inC : Fin n → Bool} {spin : Fin n}
    (hC : ClosedSilent g inC) (hs : inC spin = true) (hspin : R spin = .unit) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.collapseSelf inC spin) R) (packedExitType (List.ofFn D)) :=
  collapse_equiv' inC id spin (fun _ _ => rfl) hspin hC w (w.collapseSelf inC spin hspin)
    (fun k hk => by simp [FiniteCFG.collapseSelf, hk]) (by simp [FiniteCFG.collapseSelf, hs]) rfl

/-- **The classifier's collapse**: every diverging silent row goes to the
canonical spin `spin`. -/
theorem classify_equiv (w : Witness g BoundCtx.nil R D) {silent : Fin n → Bool} (hF : SilentFwd g R silent)
    {spin : Fin n} (hs : diverges g silent spin = true) :
    LetIter.LocallyNameless.Equiv pe (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil (graphTm g R)
      (graphTm (g.collapseSelf (diverges g silent) spin) R) (packedExitType (List.ofFn D)) :=
  collapseSelf_equiv w (diverges_closed hF) hs (hF.unit spin (diverges_silent g silent hs))

end Compile

end Silmaril.Isotope.LambdaSSA.Acyclic.FlatLetCase
