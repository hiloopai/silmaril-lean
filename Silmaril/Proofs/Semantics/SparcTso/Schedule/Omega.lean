module

public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Lin

/-!
# The flushes of `s(P,L)` are ordered as their writes: `ω` for `s(P,L)`

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

* `reachInr`: a path of generators from `(1,w)` only reaches events strictly above
  `w` in `P`. Rule 4 is the only step that could go back: `(0,q) < (1,w')` with
  `w' <_P q`. An incomparable `w'` is excluded by axiom J, and `w' ≤_P w` by the
  irreflexivity of `<_{s(P,L)}`.
* `schedLt_inr_iff`: `(1,w) < (1,w') ↔ w <_P w'`.
* `schedBalancing`: `(0,w) ↦ (1,w)` is an `ω` for `s(P,L)` (Lemma 4.1's data).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w} {P : TPomset Loc Val} {T : P.E → P.E → Prop}

/-- Where a path of generators from `(1,w)` can end. -/
def ReachInr (P : TPomset Loc Val) (w : P.E) : Ev P → Prop
  | .inl q => P.lt w q
  | .inr w' => P.lt w w'.1

section

variable (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hS : AxS P T) (hJ : AxJ P T)
  (hskip : SkipOp P T) (hirr : ∀ a, ¬ T a a) (htr : ∀ {a b c}, T a b → T b c → T a c)
  (hsirr : ∀ a, ¬ SchedLt P T a a)

include hS hirr htr in
theorem lt_of_flushFlush {w w' : P.E} (hw : (P.label w).IsWrite) (hw' : (P.label w').IsWrite)
    (hc : Comp P w w') (h : T w w') : P.lt w w' := by
  rcases write_le_of_comp hS hirr htr hw hw' hc h with rfl | h'
  · exact absurd h (hirr _)
  · exact h'

include hpo hL hS hJ hskip hirr htr hsirr in
theorem reachInr {w : {w : P.E // (P.label w).IsWrite}} {b : Ev P}
    (h : SchedLt P T (.inr w) b) : ReachInr P w.1 b := by
  classical
  induction h with
  | single h =>
    cases h with
    | @flushFlush _ w' hc hT => exact lt_of_flushFlush hS hirr htr w.2 w'.2 hc hT
    | @afterFlush _ p hc hT hp => exact lt_of_comp_nonwrite hpo hL hskip hirr htr hp hc hT
  | @tail b c hab hbc ih =>
    cases hbc with
    | po h => exact P.lt_trans ih h
    | @flushFlush w₁ w₂ hc hT =>
      exact P.lt_trans ih (lt_of_flushFlush hS hirr htr w₁.2 w₂.2 hc hT)
    | bufFlush _ => exact ih
    | @afterFlush w₁ p hc hT hp =>
      exact P.lt_trans ih (lt_of_comp_nonwrite hpo hL hskip hirr htr hp hc hT)
    | @beforeFlush q w' hc hT =>
      have hpath : SchedLt P T (.inr w) (.inr w') := .tail hab (.beforeFlush hc hT)
      by_cases h₁ : P.lt w.1 w'.1
      · exact h₁
      by_cases h₂ : w.1 = w'.1
      · exact absurd (Subtype.ext h₂ ▸ hpath) (hsirr _)
      by_cases h₃ : P.lt w'.1 w.1
      · exact absurd (Relation.TransGen.tail hpath
          (.flushFlush (Or.inl (Or.inr h₃)) (hS _ _ w'.2 w.2 h₃))) (hsirr _)
      rcases hc with hc | hc
      · exact absurd (lt_le ih hc) h₁
      · rcases hc with hc | hc
        · exact absurd (hc ▸ ih) h₁
        · have hi : P.Incomparable w.1 w'.1 :=
            ⟨fun h => h.elim h₂ h₁, fun h => h.elim (fun e => h₂ e.symm) h₃⟩
          exact absurd (htr hT (hJ w.1 w'.1 q ih hc hi).2) (hirr q)

include hpo hL hS hJ hskip hirr htr hsirr in
theorem schedLt_inr_iff {w w' : {w : P.E // (P.label w).IsWrite}} :
    SchedLt P T (.inr w) (.inr w') ↔ P.lt w.1 w'.1 :=
  ⟨reachInr hpo hL hS hJ hskip hirr htr hsirr,
    fun h => .single (.flushFlush (Or.inl (Or.inr h)) (hS _ _ w.2 w'.2 h))⟩

end

theorem isBufWrite_buffer {a : Act Loc Val} (ha : a.IsPo) : (a.buffer).IsBufWrite ↔ a.IsWrite := by
  cases a <;> simp_all [Act.buffer, Act.IsBufWrite, Act.IsWrite, Act.IsPo]

theorem not_isBufWrite_of_write {a : Act Loc Val} (ha : a.IsWrite) : ¬ a.IsBufWrite := by
  cases a <;> simp_all [Act.IsBufWrite, Act.IsWrite]

/-- The `ω` of `s(P,L)`: `(0,w) ↦ (1,w)`. -/
def schedEquiv (hpo : ∀ e, (P.label e).IsPo) (hsirr : ∀ a, ¬ SchedLt P T a a) :
    (relabel Act.unbuffer ((sched P T hsirr).restrict {a | a.IsBufWrite})).E ≃
      ((sched P T hsirr).restrict {a | a.IsWrite}).E where
  toFun
    | ⟨.inl p, h⟩ => ⟨.inr ⟨p, (isBufWrite_buffer (hpo p)).1 h⟩, (isBufWrite_buffer (hpo p)).1 h⟩
    | ⟨.inr w, h⟩ => absurd h (not_isBufWrite_of_write w.2)
  invFun
    | ⟨.inr w, _⟩ => ⟨.inl w.1, (isBufWrite_buffer (hpo w.1)).2 w.2⟩
    | ⟨.inl p, h⟩ => absurd h (buffer_not_write hpo p)
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr w, h⟩ => absurd h (not_isBufWrite_of_write w.2)
  right_inv
    | ⟨.inr _, _⟩ => rfl
    | ⟨.inl p, h⟩ => absurd h (buffer_not_write hpo p)

/-- `ω` for `s(P,L)`. -/
def schedBalancing (hpo : ∀ e, (P.label e).IsPo) (hL : AxL P T) (hS : AxS P T) (hF : AxF P T)
    (hJ : AxJ P T) (hskip : SkipOp P T) (hirr : ∀ a, ¬ T a a)
    (htr : ∀ {a b c}, T a b → T b c → T a c) (hsirr : ∀ a, ¬ SchedLt P T a a) :
    Balancing (sched P T hsirr) where
  toIso := {
    toEquiv := schedEquiv hpo hsirr
    lt_iff
      | ⟨.inl _, _⟩, ⟨.inl _, _⟩ =>
        (schedLt_inr_iff hpo hL hS hJ hskip hirr htr hsirr).trans
          (schedLt_inl_iff hpo hL hS hF hskip hirr htr).symm
      | ⟨.inr w, h⟩, _ => absurd h (not_isBufWrite_of_write w.2)
      | ⟨.inl _, _⟩, ⟨.inr w, h⟩ => absurd h (not_isBufWrite_of_write w.2)
    label_eq
      | ⟨.inl p, _⟩ => (unbuffer_buffer hpo p).symm
      | ⟨.inr w, h⟩ => absurd h (not_isBufWrite_of_write w.2) }
  lt_apply
    | ⟨.inl p, h⟩ => .single (.bufFlush ⟨p, (isBufWrite_buffer (hpo p)).1 h⟩)
    | ⟨.inr w, h⟩ => absurd h (not_isBufWrite_of_write w.2)

end Silmaril.Proofs.Semantics.SparcTso.Schedule
