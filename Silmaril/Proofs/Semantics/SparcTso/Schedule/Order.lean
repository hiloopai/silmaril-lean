module

public import Silmaril.Semantics.SparcTso.Schedule.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat

/-!
# The order of `s(P,L)`: acyclicity and the program-order layer

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

* `transGen_key`: every corrected generator, hence every step of `<_{s(P,L)}`,
  strictly increases a lexicographic key built from ranks in `L`. Writes `(0,w)`
  are keyed by the least `L`-rank above them in `P`. Only `L` being a strict
  order, axiom L, `SkipOp` and finiteness are used.
* `reach_inl`: a path of generators from `(0,p)` to `(0,p')` gives `p <_P p'`.
  Detours through the global-write layer are closed by axioms S and F.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w} {P : TPomset Loc Val} {T : P.E → P.E → Prop}

theorem le_trans' {a b c : P.E} (h₁ : P.le a b) (h₂ : P.le b c) : P.le a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · rcases h₂ with rfl | h₂
    · exact Or.inr h₁
    · exact Or.inr (P.lt_trans h₁ h₂)

theorem le_lt {a b c : P.E} (h₁ : P.le a b) (h₂ : P.lt b c) : P.lt a c := by
  rcases h₁ with rfl | h₁
  · exact h₂
  · exact P.lt_trans h₁ h₂

/-- A non-write event of a program order precedes its `P`-successors in `L`. -/
theorem nonwrite_lt (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hskip : SkipOp P T)
    {p a : P.E} (hp : ¬ (P.label p).IsWrite) (h : P.lt p a) : T p a := by
  have hpo := hpo p
  cases hl : P.label p with
  | write x v => simp [hl, Act.IsWrite] at hp
  | read x v => exact hL p a (by simp [hl, Act.IsRead]) h
  | skip => exact hskip p a hl h
  | bufWrite x v => simp [hl, Act.IsPo] at hpo

/-! ## Ranks and keys -/

/-- `L`-rank: the number of `L`-predecessors. -/
noncomputable def rk (T : P.E → P.E → Prop) (p : P.E) : ℕ := Set.ncard {a | T a p}

/-- `P`-height: the number of `P`-predecessors. -/
noncomputable def ht (P : TPomset Loc Val) (p : P.E) : ℕ := Set.ncard {a | P.lt a p}

/-- The least `L`-rank of an event weakly above `p` in `P`. -/
noncomputable def mrk (T : P.E → P.E → Prop) (p : P.E) : ℕ := sInf (rk T '' {a | P.le p a})

theorem rk_lt [Finite P.E] (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
    {a b : P.E} (h : T a b) : rk T a < rk T b :=
  Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset fun _ hc => htr hc h).2 ⟨a, h, hirr a⟩) (Set.toFinite _)

theorem ht_lt [Finite P.E] {a b : P.E} (h : P.lt a b) : ht P a < ht P b :=
  Set.ncard_lt_ncard
    ((Set.ssubset_iff_of_subset fun _ hc => P.lt_trans hc h).2 ⟨a, h, P.lt_irrefl a⟩)
    (Set.toFinite _)

theorem mrk_le {p a : P.E} (h : P.le p a) : mrk T p ≤ rk T a := Nat.sInf_le ⟨a, h, rfl⟩

theorem mrk_mem (p : P.E) : ∃ a, P.le p a ∧ rk T a = mrk T p :=
  Nat.sInf_mem (s := rk T '' {a | P.le p a}) ⟨_, p, Or.inl rfl, rfl⟩

theorem mrk_mono {p p' : P.E} (h : P.le p p') : mrk T p ≤ mrk T p' := by
  obtain ⟨a, ha, he⟩ := mrk_mem (T := T) p'
  exact he ▸ mrk_le (le_trans' h ha)

theorem lt_le {a b c : P.E} (h₁ : P.lt a b) (h₂ : P.le b c) : P.lt a c := by
  rcases h₂ with rfl | h₂
  · exact h₁
  · exact P.lt_trans h₁ h₂

theorem rk_lt_mrk [Finite P.E] (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T)
    (hskip : SkipOp P T) (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
    {p p' : P.E} (hp : ¬ (P.label p).IsWrite) (h : P.lt p p') : rk T p < mrk T p' := by
  obtain ⟨a, ha, he⟩ := mrk_mem (T := T) p'
  exact he ▸ rk_lt hirr htr (nonwrite_lt hpo hL hskip hp (lt_le h ha))

theorem mrk_eq_rk (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hskip : SkipOp P T)
    [Finite P.E] (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
    {p : P.E} (hp : ¬ (P.label p).IsWrite) : mrk T p = rk T p := by
  refine le_antisymm (mrk_le (Or.inl rfl)) ?_
  obtain ⟨a, ha, he⟩ := mrk_mem (T := T) p
  rcases ha with rfl | ha
  · exact he.le
  · exact he ▸ (rk_lt hirr htr (nonwrite_lt hpo hL hskip hp ha)).le

/-- Lexicographic order on `ℕ × ℕ × ℕ`. -/
def KLt (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ (a.2.1 < b.2.1 ∨ (a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)))

theorem kLt_trans {a b c : ℕ × ℕ × ℕ} (h₁ : KLt a b) (h₂ : KLt b c) : KLt a c := by
  unfold KLt at *; omega

theorem kLt_irrefl (a : ℕ × ℕ × ℕ) : ¬ KLt a a := by unfold KLt; omega

open Classical in
/-- The key of an event of `s(P,L)`: `(0,w)` for a global write `w` is
`(mrk w, 0, ht w)`; every identified event `e` is `(rk e, 1, 0)`. -/
noncomputable def key (P : TPomset Loc Val) (T : P.E → P.E → Prop) : Ev P → ℕ × ℕ × ℕ
  | .inl p => if (P.label p).IsWrite then (mrk T p, 0, ht P p) else (rk T p, 1, 0)
  | .inr w => (rk T w.1, 1, 0)

section Key

variable [Finite P.E] (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hskip : SkipOp P T)
  (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
include hpo hL hskip hirr htr

theorem gen_key {a b : Ev P} (h : Gen P T a b) : KLt (key P T a) (key P T b) := by
  cases h with
  | @po p p' h =>
    have h₁ := mrk_mono (T := T) (Or.inr h)
    by_cases hp : (P.label p).IsWrite <;> by_cases hp' : (P.label p').IsWrite <;>
      simp only [key, hp, hp', ↓reduceIte, KLt, true_and]
    · have := ht_lt h; omega
    · have := mrk_eq_rk hpo hL hskip hirr htr hp'; omega
    · have := rk_lt_mrk hpo hL hskip hirr htr hp h; omega
    · have := rk_lt hirr htr (nonwrite_lt hpo hL hskip hp h); omega
  | flushFlush _ h => simp only [key, KLt]; have := rk_lt hirr htr h; omega
  | bufFlush w =>
    have := mrk_le (P := P) (T := T) (p := w.1) (a := w.1) (Or.inl rfl)
    simp only [key, w.2, ↓reduceIte, KLt]; omega
  | @beforeFlush p w _ h =>
    have := rk_lt hirr htr h
    have := mrk_le (P := P) (T := T) (p := p) (a := p) (Or.inl rfl)
    by_cases hp : (P.label p).IsWrite <;> simp only [key, hp, ↓reduceIte, KLt, true_and] <;> omega
  | afterFlush _ h hp =>
    have := rk_lt hirr htr h
    simp only [key, hp, ↓reduceIte, KLt, true_and]; omega

theorem transGen_key {a b : Ev P} (h : SchedLt P T a b) : KLt (key P T a) (key P T b) := by
  induction h with
  | single h => exact gen_key hpo hL hskip hirr htr h
  | tail _ h ih => exact kLt_trans ih (gen_key hpo hL hskip hirr htr h)

theorem schedLt_irrefl (a : Ev P) : ¬ SchedLt P T a a := fun h =>
  kLt_irrefl _ (transGen_key hpo hL hskip hirr htr h)

end Key

/-! ## The program-order layer -/

/-- Where a path of generators from `(0,p)` can end. -/
def Reach (P : TPomset Loc Val) (T : P.E → P.E → Prop) (p : P.E) : Ev P → Prop
  | .inl q => P.lt p q
  | .inr w => ∃ q w₀, P.le p q ∧ (P.label w₀).IsWrite ∧ (q = w₀ ∨ (Comp P q w₀ ∧ T q w₀)) ∧
      P.le w₀ w.1

section Reach

variable (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hS : AxS P T) (hF : AxF P T)
  (hskip : SkipOp P T) (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)

include hS hirr htr in
theorem write_le_of_comp {w w' : P.E} (hw : (P.label w).IsWrite) (hw' : (P.label w').IsWrite)
    (hc : Comp P w w') (h : T w w') : P.le w w' := by
  rcases hc with hc | (rfl | hc)
  · exact hc
  · exact Or.inl rfl
  · exact absurd (htr h (hS _ _ hw' hw hc)) (hirr _)

include hpo hL hskip hirr htr in
theorem lt_of_comp_nonwrite {w q : P.E} (hq : ¬ (P.label q).IsWrite) (hc : Comp P w q)
    (h : T w q) : P.lt w q := by
  rcases hc with (rfl | hc) | (rfl | hc)
  · exact absurd h (hirr _)
  · exact hc
  · exact absurd h (hirr _)
  · exact absurd (htr h (nonwrite_lt hpo hL hskip hq hc)) (hirr _)

include hpo hL hS hF hskip hirr htr in
/-- Leaving the program-order layer and coming back adds no order. -/
theorem detour {p q w₀ w q' : P.E} (hpq : P.le p q) (hw₀ : (P.label w₀).IsWrite)
    (hw : (P.label w).IsWrite) (h₀ : q = w₀ ∨ (Comp P q w₀ ∧ T q w₀)) (hw₀w : P.le w₀ w)
    (hq' : ¬ (P.label q').IsWrite) (hc : Comp P w q') (hT : T w q') : P.lt p q' := by
  classical
  have hwq' := lt_of_comp_nonwrite hpo hL hskip hirr htr hq' hc hT
  have hw₀q' : P.lt w₀ q' := le_lt hw₀w hwq'
  rcases h₀ with rfl | ⟨hc₀, hT₀⟩
  · exact le_lt hpq hw₀q'
  have hT₀w : T w₀ q' := by
    rcases hw₀w with rfl | hw₀w
    · exact hT
    · exact htr (hS _ _ hw₀ hw hw₀w) hT
  have hqq' : T q q' := htr hT₀ hT₀w
  rcases hc₀ with hc₀ | (rfl | hc₀)
  · exact le_lt hpq (le_lt hc₀ hw₀q')
  · exact le_lt hpq hw₀q'
  by_cases h₁ : P.lt q q'
  · exact le_lt hpq h₁
  by_cases h₂ : P.lt q' q
  · exact absurd (htr hqq' (nonwrite_lt hpo hL hskip hq' h₂)) (hirr q)
  by_cases h₃ : q = q'
  · exact absurd (h₃ ▸ hqq') (hirr q)
  have := (hF w₀ q q' hc₀ hw₀q' ⟨fun h => h.elim h₃ h₁, fun h => h.elim (Ne.symm h₃) h₂⟩).1
  exact absurd (htr hT₀ this) (hirr q)

include hpo hL hS hF hskip hirr htr in
theorem reach {p : P.E} {b : Ev P} (h : SchedLt P T (.inl p) b) : Reach P T p b := by
  induction h with
  | single h =>
    cases h with
    | po h => exact h
    | bufFlush w => exact ⟨w.1, w.1, Or.inl rfl, w.2, Or.inl rfl, Or.inl rfl⟩
    | @beforeFlush _ w hc hT =>
      exact ⟨p, w.1, Or.inl rfl, w.2, Or.inr ⟨hc, hT⟩, Or.inl rfl⟩
  | tail _ h ih =>
    cases h with
    | po h => exact P.lt_trans ih h
    | bufFlush w => exact ⟨w.1, w.1, Or.inr ih, w.2, Or.inl rfl, Or.inl rfl⟩
    | @beforeFlush _ w hc hT =>
      exact ⟨_, w.1, Or.inr ih, w.2, Or.inr ⟨hc, hT⟩, Or.inl rfl⟩
    | @flushFlush w w' hc hT =>
      obtain ⟨q, w₀, hpq, hw₀, h₀, hle⟩ := ih
      exact ⟨q, w₀, hpq, hw₀, h₀, le_trans' hle (write_le_of_comp hS hirr htr w.2 w'.2 hc hT)⟩
    | @afterFlush w q' hc hT hq' =>
      obtain ⟨q, w₀, hpq, hw₀, h₀, hle⟩ := ih
      exact detour hpo hL hS hF hskip hirr htr hpq hw₀ w.2 h₀ hle hq' hc hT

include hpo hL hS hF hskip hirr htr in
theorem schedLt_inl_iff {p p' : P.E} : SchedLt P T (.inl p) (.inl p') ↔ P.lt p p' :=
  ⟨reach hpo hL hS hF hskip hirr htr, fun h => .single (.po h)⟩

end Reach

end Silmaril.Proofs.Semantics.SparcTso.Schedule
