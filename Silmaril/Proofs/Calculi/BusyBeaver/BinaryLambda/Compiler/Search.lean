module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Defs
public import Silmaril.Proofs.Calculi.BusyBeaver.BinaryLambda.Compiler.HeadSpine

public section

open scoped Cslib.LambdaCalculus.LocallyNameless.Untyped.Term

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs

private abbrev L := Lambda
open Cslib.LambdaCalculus.LocallyNameless.Untyped.Term
open Relation (ReflTransGen TransGen)

theorem lcAt_toLambda (d : Nat) (t : Term) :
    LcAt d (toLambda t) = true ↔ WellScoped d t := by
  induction t generalizing d <;> simp [toLambda, LcAt, WellScoped, *]

theorem closed_toLambda {t : Term} (ht : Closed t) : (toLambda t).LC :=
  (lcAt_iff_LC _).mp ((lcAt_toLambda 0 t).mpr ht)

theorem scoped_mono {t : Term} {d e : Nat} (h : WellScoped d t) (hle : d ≤ e) :
    WellScoped e t := by
  induction t generalizing d e with
  | var i => exact Nat.lt_of_lt_of_le h hle
  | lam b ih => exact ih h (Nat.succ_le_succ hle)
  | app f a ihf iha => exact ⟨ihf h.1 hle, iha h.2 hle⟩

theorem closed_ofSKI (s : Cslib.SKI) : Closed (ofSKI s) := by
  induction s with
  | S => decide
  | K => decide
  | I => decide
  | app f a hf ha => exact ⟨hf, ha⟩

private theorem closed_identity : Closed identity := closed_ofSKI _
private theorem closed_successor : Closed successor := closed_ofSKI _

theorem closed_search {test input fuel : Term}
    (ht : Closed test) (hi : Closed input) (hk : Closed fuel) :
    Closed (search test input fuel) := by
  have hR : Closed (round test) := by
    have hTest := scoped_mono ht (Nat.zero_le 3)
    have hId := scoped_mono closed_identity (Nat.zero_le 3)
    have hSucc := scoped_mono closed_successor (Nat.zero_le 3)
    simp [round, WellScoped, hTest, hId, hSucc]
  exact ⟨⟨⟨hR, hR⟩, hi⟩, hk⟩

private theorem fv_toLambda (t : Term) : (toLambda t).fv = ∅ := by
  induction t <;> simp [toLambda, *]

private theorem subst_toLambda (t : Term) (x : Nat) (u : L) :
    (toLambda t)[x := u] = toLambda t :=
  subst_fresh _ _ _ (by simp [fv_toLambda])

private theorem head_selector (b : Bool) (a z : L) (ha : a.LC) (hz : z.LC) :
    ReflTransGen CBN (.app (.app (toLambda (selector b)) a) z) (if b then a else z) := by
  have hb : (toLambda (selector b)).LC := closed_toLambda (by cases b <;> decide)
  cases b
  · refine .head (.app hz (.base (.beta hb ha))) ?_
    exact .single (.base (.beta (closed_toLambda closed_identity) hz))
  · refine .head (.app hz (.base (.beta hb ha))) ?_
    have ha' : LC (.abs a) := .abs ∅ a (fun x _ => by
      simpa only [open', open_lc 0 (.fvar x) a ha] using ha)
    have hstep : CBN (.app (.abs a) z) a := by
      simpa only [open', open_lc 0 z a ha] using CBN.base (.beta ha' hz)
    simpa [selector, toLambda, open', openRec] using (ReflTransGen.single hstep)

private theorem head_select {s a z : Term} (flag : Bool)
    (hscope : Closed s) (ha : Closed a) (hz : Closed z)
    (hs : ReflTransGen FullBeta (toLambda s) (toLambda (selector flag))) :
    ReflTransGen CBN (toLambda (.app (.app s a) z))
      (if flag then toLambda a else toLambda z) := by
  let x : L := .fvar 0
  let y : L := .fvar 1
  have hx : x.LC := .fvar 0
  have hy : y.LC := .fvar 1
  have h : ReflTransGen FullBeta (.app (.app (toLambda s) x) y) (if flag then x else y) :=
    (FullBeta.redex_app_l_cong (FullBeta.redex_app_l_cong hs hx) hy).trans
      (CBN.to_redex (head_selector flag x y hx hy))
  have hhead : ReflTransGen CBN (.app (.app (toLambda s) x) y) (if flag then x else y) := by
    cases flag
    · exact head_to_fvar (.app (.app (closed_toLambda hscope) hx) hy) h
    · exact head_to_fvar (.app (.app (closed_toLambda hscope) hx) hy) h
  have hplug := CBN.steps_subst 1 (CBN.steps_subst 0 hhead (closed_toLambda ha))
    (closed_toLambda hz)
  have e : ((toLambda s).app x |>.app y)[0 := toLambda a][1 := toLambda z] =
      toLambda (.app (.app s a) z) := by
    simp only [x, y, subst_app, subst_fvar, subst_toLambda, ite_true,
      ite_eq_right (by decide : (0 : Nat) ≠ 1)]
    rfl
  rw [e] at hplug
  cases flag
  · simpa only [Bool.false_eq_true, ite_false, x, y, subst_fvar,
      ite_eq_right (by decide : (0 : Nat) ≠ 1), ite_true] using hplug
  · simpa only [ite_true, x, y, subst_fvar, ite_true, subst_toLambda] using hplug

private theorem head_search_unfold (test input fuel : Term)
    (ht : Closed test) (hi : Closed input) (hk : Closed fuel) :
    TransGen CBN (toLambda (search test input fuel))
      (.app (.app (toLambda (.app (.app test input) fuel)) (toLambda identity))
        (toLambda (search test input (.app successor fuel)))) := by
  have hSearch := closed_search ht hi hk
  have hR : (toLambda (round test)).LC := closed_toLambda hSearch.1.1.1
  have hI := closed_toLambda hi
  have hK := closed_toLambda hk
  have hSucc := closed_toLambda closed_successor
  have hId := closed_toLambda closed_identity
  let body : L := .abs (.abs (.app
    (.app (.app (.app (toLambda test) (.bvar 1)) (.bvar 0)) (toLambda identity))
    (.app (.app (.app (.bvar 2) (.bvar 2)) (.bvar 1))
      (.app (toLambda successor) (.bvar 0)))))
  have hR' : (abs body).LC := hR
  have h₁ := CBN.app hK (CBN.app hI (CBN.base (.beta hR' hR)))
  have h₂lc := beta_lc hR' hR
  let body₁ : L := .abs (.app
    (.app (.app (.app (toLambda test) (.bvar 1)) (.bvar 0)) (toLambda identity))
    (.app (.app (.app (toLambda (round test)) (toLambda (round test))) (.bvar 1))
      (.app (toLambda successor) (.bvar 0))))
  have hop₁ : body.open' (toLambda (round test)) = .abs body₁ := by
    simp [body, body₁, open', openRec,
      open_lc _ _ _ (closed_toLambda ht), open_lc _ _ _ hId, open_lc _ _ _ hSucc]
  rw [hop₁] at h₁ h₂lc
  have h₂ := CBN.app hK (CBN.base (.beta h₂lc hI))
  have h₃lc := beta_lc h₂lc hI
  let body₂ : L := .app
    (.app (.app (.app (toLambda test) (toLambda input)) (.bvar 0)) (toLambda identity))
    (.app (.app (.app (toLambda (round test)) (toLambda (round test))) (toLambda input))
      (.app (toLambda successor) (.bvar 0)))
  have hop₂ : body₁.open' (toLambda input) = .abs body₂ := by
    simp [body₁, body₂, open', openRec, open_lc _ _ _ (closed_toLambda ht),
      open_lc _ _ _ hR, open_lc _ _ _ hId, open_lc _ _ _ hSucc]
  rw [hop₂] at h₂ h₃lc
  have h₃ : CBN (.app (.abs body₂) (toLambda fuel)) (body₂.open' (toLambda fuel)) :=
    .base (.beta h₃lc hK)
  have hop₃ : body₂.open' (toLambda fuel) =
      .app (.app (toLambda (.app (.app test input) fuel)) (toLambda identity))
        (toLambda (search test input (.app successor fuel))) := by
    simp [body₂, search, toLambda, open', openRec, open_lc _ _ _ (closed_toLambda ht),
      open_lc _ _ _ hR, open_lc _ _ _ hI, open_lc _ _ _ hId, open_lc _ _ _ hSucc]
  rw [hop₃] at h₃
  exact .head h₁ (.head h₂ (.single h₃))

private theorem trans_has_head {a b : L} (h : TransGen CBN a b) :
    ∃ u, CBN a u ∧ ReflTransGen CBN u b := by
  induction h using TransGen.head_induction_on with
  | single h => exact ⟨_, h, .refl⟩
  | head h hrest _ => exact ⟨_, h, hrest.to_reflTransGen⟩

private theorem normal_iff_hit (stage : Nat → L) (hit : Nat → Bool)
    (found : ∀ k, hit k = true → ReflTransGen CBN (stage k) (toLambda identity))
    (next : ∀ k, hit k = false → TransGen CBN (stage k) (stage (k + 1))) :
    Normalizes (stage 0) ↔ ∃ k, hit k = true := by
  classical
  constructor
  · intro hn
    by_contra miss
    have failed (k : Nat) : hit k = false := Bool.eq_false_of_not_eq_true (fun h => miss ⟨k, h⟩)
    let P : L → Prop := fun s => ∃ k, ReflTransGen CBN s (stage k)
    apply no_normal_of_head_progress (P := P) _ (show P (stage 0) from ⟨0, .refl⟩) hn
    intro s hs
    obtain ⟨k, hk⟩ := hs
    rcases hk.cases_head with rfl | ⟨v, hv, hvk⟩
    · obtain ⟨v, hv, hrest⟩ := trans_has_head (next k (failed k))
      exact ⟨v, hv, k + 1, hrest⟩
    · exact ⟨v, hv, k, hvk⟩
  · intro h
    have reaches : ∀ k, k ≤ Nat.find h → ReflTransGen CBN (stage 0) (stage k) := by
      intro k
      induction k with
      | zero => intro _; exact .refl
      | succ k ih =>
        intro hk
        have miss : hit k = false :=
          Bool.eq_false_of_not_eq_true (Nat.find_min h (Nat.lt_of_succ_le hk))
        exact (ih (Nat.le_of_succ_le hk)).trans (next k miss).to_reflTransGen
    exact ⟨_, CBN.to_redex ((reaches _ le_rfl).trans (found _ (Nat.find_spec h))), rfl⟩

theorem search_normalizes (test input : Term) (fuel : Nat → Term) (hit : Nat → Bool)
    (ht : Closed test) (hi : Closed input) (hk : ∀ k, Closed (fuel k))
    (hnext : ∀ k, fuel (k + 1) = .app successor (fuel k))
    (test_correct : ∀ k, ReflTransGen FullBeta
      (toLambda (.app (.app test input) (fuel k))) (toLambda (selector (hit k)))) :
    Normalizes (toLambda (search test input (fuel 0))) ↔ ∃ k, hit k = true := by
  have round_unfold (k : Nat) := head_search_unfold test input (fuel k) ht hi (hk k)
  have select_step (k : Nat) :
      ReflTransGen CBN
        (toLambda (.app (.app (.app (.app test input) (fuel k)) identity)
          (search test input (fuel (k + 1)))))
        (if hit k then toLambda identity else toLambda (search test input (fuel (k + 1)))) :=
    head_select (hit k) ⟨⟨ht, hi⟩, hk k⟩ closed_identity
      (closed_search ht hi (hk (k + 1))) (test_correct k)
  apply normal_iff_hit (fun k => toLambda (search test input (fuel k))) hit
  · intro k ok
    have hsel := select_step k
    simp only [ok, ite_true] at hsel
    exact (round_unfold k).to_reflTransGen.trans (hnext k ▸ hsel)
  · intro k miss
    have hsel := select_step k
    simp only [miss, Bool.false_eq_true, ite_false] at hsel
    have hunfold := round_unfold k
    rw [← hnext k] at hunfold
    exact hunfold.trans_left hsel

end Silmaril.Calculi.BusyBeaver.BinaryLambda.Compiler.Proofs
