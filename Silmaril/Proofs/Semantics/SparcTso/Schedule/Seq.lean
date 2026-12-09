module

public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Order
public import Silmaril.Semantics.StrictOrderExtension.Defs

/-!
# The sequencing invariant of `s(P,L)`

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

Let `D` be a sequential cut of `P`: every `D`-event precedes every other event, so
`P ≅ P↾D ; P↾¬D`. A global write `w ∈ D` is *early* when `L` puts it before every
non-write outside `D`, and *late* otherwise. `First` is `(0,p)` for `p ∈ D` together
with `(1,w)` for early `w`.

`first_lt`: every `First` event is below every other event of `s(P,L)`. So `s(P,L)` is
the concatenation of its two parts (`isoConcat`). The late writes are the
buffer that the first part hands to the second: their flushes run inside the second
part. The proof uses axioms S and J, the totality of `L`, and that every write outside
`D` has a non-write `P`-predecessor outside `D` (the expression it assigns).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe u v w

variable {Loc : Type v} {Val : Type w} {P : TPomset Loc Val} {T : P.E → P.E → Prop}

theorem first_lt (hT : ∀ {a b c}, T a b → T b c → T a c) (hirr : ∀ a, ¬ T a a)
    (htot : StrictOrderExtension.Total T) (hS : AxS P T) (hJ : AxJ P T)
    {D : P.E → Prop} (hD : ∀ a b, D a → ¬ D b → P.lt a b)
    (hg : ∀ q, ¬ D q → (P.label q).IsWrite →
      ∃ q', ¬ D q' ∧ ¬ (P.label q').IsWrite ∧ P.lt q' q)
    {e₁ e₂ : Ev P} (h₁ : First P T D e₁) (h₂ : ¬ First P T D e₂) : SchedLt P T e₁ e₂ := by
  classical
  -- a late write has a witness outside `D` before it in `L`
  have late : ∀ w : P.E, D w → ¬ Early P T D w →
      ∃ q, ¬ D q ∧ ¬ (P.label q).IsWrite ∧ T q w := by
    intro w hw hlate
    simp only [Early, not_forall] at hlate
    obtain ⟨q, hq, hqw, hn⟩ := hlate
    refine ⟨q, hq, hqw, ?_⟩
    rcases htot w q (fun h => hq (h ▸ hw)) with h | h
    · exact absurd h hn
    · exact h
  cases e₁ with
  | inl p =>
    cases e₂ with
    | inl q => exact .single (.po (hD p q h₁ (by simpa [First] using h₂)))
    | inr w' =>
      by_cases hw' : D w'.1
      · obtain ⟨q, hq, hqw, hT'⟩ := late w'.1 hw' fun he => h₂ ⟨hw', he⟩
        exact .tail (.single (.po (hD p q h₁ hq)))
          (.beforeFlush (Or.inr (Or.inr (hD _ _ hw' hq))) hT')
      · exact .tail (.single (.po (hD p w'.1 h₁ hw'))) (.bufFlush w')
  | inr w =>
    obtain ⟨hw, he⟩ := h₁
    cases e₂ with
    | inl q =>
      have hq : ¬ D q := by simpa [First] using h₂
      by_cases hqw : (P.label q).IsWrite
      · obtain ⟨q', hq', hq'w, hlt⟩ := hg q hq hqw
        exact .tail (.single (.afterFlush (Or.inl (Or.inr (hD _ _ hw hq')))
          (he q' hq' hq'w) hq'w)) (.po hlt)
      · exact .single (.afterFlush (Or.inl (Or.inr (hD _ _ hw hq))) (he q hq hqw) hqw)
    | inr w' =>
      by_cases hw' : D w'.1
      · obtain ⟨q, hq, hqw, hT'⟩ := late w'.1 hw' fun he' => h₂ ⟨hw', he'⟩
        refine .single (.flushFlush ?_ (hT (he q hq hqw) hT'))
        by_contra hc
        have hi : P.Incomparable w.1 w'.1 := ⟨fun h => hc (Or.inl h), fun h => hc (Or.inr h)⟩
        exact hirr _ (hT hT' (hJ w.1 w'.1 q (hD _ _ hw hq) (hD _ _ hw' hq) hi).2)
      · have hlt := hD _ _ hw hw'
        exact .single (.flushFlush (Or.inl (Or.inr hlt)) (hS _ _ w.2 w'.2 hlt))

open Classical in
/-- Send an event to its part. -/
noncomputable def splitPart {L : Type*} (Q : Pomset.{0} L) (S : Q.E → Prop) (e : Q.E) :
    (concat (Q.induced S) (Q.induced fun e => ¬ S e)).E :=
  if hS : S e then .inl ⟨e, hS⟩ else .inr ⟨e, hS⟩

open Classical in
/-- A pomset whose `S`-events all precede its other events is the concatenation of
its two parts. -/
noncomputable def isoConcat {L : Type*} (Q : Pomset.{0} L) (S : Q.E → Prop)
    (h : ∀ a b, S a → ¬ S b → Q.lt a b) :
    Iso Q (concat (Q.induced S) (Q.induced fun e => ¬ S e)) where
  toEquiv := {
    toFun := splitPart Q S
    invFun
      | .inl e => e.1
      | .inr e => e.1
    left_inv e := by
      by_cases hS : S e <;> simp only [splitPart, hS, ↓reduceDIte]
    right_inv
      | .inl e => by simp only [splitPart, e.2, ↓reduceDIte]; rfl
      | .inr e => by simp only [splitPart, e.2, ↓reduceDIte]; rfl }
  lt_iff a b := by
    show (concat _ _).lt (splitPart Q S a) (splitPart Q S b) ↔ _
    by_cases ha : S a <;> by_cases hb : S b <;> simp only [splitPart, ha, hb, ↓reduceDIte]
    · exact Iff.rfl
    · exact iff_of_true trivial (h a b ha hb)
    · exact iff_of_false id fun hab => Q.lt_irrefl a (Q.lt_trans hab (h b a hb ha))
    · exact Iff.rfl
  label_eq a := by
    show (concat _ _).label (splitPart Q S a) = _
    by_cases ha : S a <;> simp only [splitPart, ha, ↓reduceDIte] <;> rfl

end Silmaril.Proofs.Semantics.SparcTso.Schedule
