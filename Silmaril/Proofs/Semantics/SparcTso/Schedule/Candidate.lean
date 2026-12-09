module

public import Silmaril.Semantics.SparcTso.Schedule.Defs
public import Silmaril.Semantics.SparcTso.Soundness.Defs
public import Silmaril.Semantics.SparcTso.Soundness.Thms
public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Counterexample

/-!
# Orders read off TSO pomsets satisfy `SkipOp`

Soundness (§4.1) reads the order `<_T` on `U(P')` off a linearisation of `P'` by
`Balancing.candOrder`. A `δ` represents itself, and every event above it in `U(P')`
is represented by an event above it in `P'` (itself, or its global write `ω(b) > b`).
So `candOrder` satisfies `SkipOp` whenever the ranks extend `<_{P'}`
(`candOrder_skipOp`), and so does every order transported from it along an
isomorphism (`skipOp_isoOrder`). The order `x := v <_L δ` of `LiteralSkip` violates
`SkipOp`, so it is not of this form (`LiteralSkip.not_candOrder`).
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe u u' v w

variable {Loc : Type v} {Val : Type w}

theorem skip_of_unbuffer {a : Act Loc Val} (h : Act.unbuffer a = .skip) : a = .skip := by
  cases a <;> simp_all [Act.unbuffer]

theorem not_bufWrite_of_skip {a : Act Loc Val} (h : a = .skip) : ¬ a.IsBufWrite := by
  subst h; simp [Act.IsBufWrite]

theorem le_img {P : TPomset Loc Val} (ω : Balancing P) (e : P.E) : P.le e (ω.img e) := by
  unfold Balancing.img
  by_cases he : (P.label e).IsBufWrite
  · simp only [he, ↓reduceDIte]; exact Or.inr (ω.lt_apply ⟨e, he⟩)
  · simp only [he, ↓reduceDIte]; exact Or.inl rfl

theorem candOrder_skipOp {P : TPomset Loc Val} (ω : Balancing P) {rk : P.E → ℕ}
    (hmono : ∀ a b, P.lt a b → rk a < rk b) : SkipOp (unbuffer P) (ω.candOrder rk) := by
  intro d a hd hlt
  have hd' : P.label d.1 = .skip := skip_of_unbuffer hd
  have hrep : ω.rep d = d.1 := by
    simp [Balancing.rep, Balancing.img, not_bufWrite_of_skip hd']
  unfold Balancing.candOrder
  rw [hrep]
  rcases le_img ω a.1 with h | h
  · exact hmono _ _ (show P.lt d.1 (ω.img a.1) by rw [← h]; exact hlt)
  · exact hmono _ _ (P.lt_trans hlt h)

theorem skipOp_isoOrder {P : Pomset.{u} (Act Loc Val)} {Q : Pomset.{u'} (Act Loc Val)}
    (e : Iso P Q) {T : P.E → P.E → Prop} (h : ∀ d a, P.label d = .skip → P.lt d a → T d a)
    (d a : Q.E) (hd : Q.label d = .skip) (hlt : Q.lt d a) : isoOrder e T d a := by
  refine h _ _ ?_ ?_
  · rw [← e.label_eq, Equiv.apply_symm_apply]; exact hd
  · rw [← e.lt_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hlt

namespace LiteralSkip

open Silmaril.Semantics.SparcTso.Schedule.LiteralSkip

/-- No order read off a well-balanced `P'` with `U(P') ≅ δ → x := v`, ranked by any `rk`
that extends `<_{P'}`, is `x := v <_L δ`. -/
theorem not_candOrder (x : Loc) (v : Val) (P' : TPomset Loc Val) (ω : Balancing P')
    (rk : P'.E → ℕ) (hmono : ∀ a b, P'.lt a b → rk a < rk b)
    (e : Iso (unbuffer P') (pomset x v)) : isoOrder e (ω.candOrder rk) ≠ ord x v := by
  intro h
  have := skipOp_isoOrder e (candOrder_skipOp ω hmono) (d x v) (w x v) rfl
    ((lt_iff x v _ _).2 ⟨rfl, rfl⟩)
  rw [h] at this
  exact d_ne_w x v this.1

end LiteralSkip

end Silmaril.Proofs.Semantics.SparcTso.Schedule
