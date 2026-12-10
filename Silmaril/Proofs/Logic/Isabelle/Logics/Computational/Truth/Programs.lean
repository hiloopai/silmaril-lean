module

public import Silmaril.Logic.Isabelle.Logics.Computational.Truth.Defs

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth

open Silmaril.Logic.Isabelle.Logics Computational CCL Computational.Truth

variable {s t : Term} {b : Bool}

private theorem maximal (h : Below (.bit b) t) : Eval t (.bit b) := by
  obtain ⟨w, e, m⟩ := h.unfold _ (.bit b)
  cases w with
  | bit => cases m; exact e
  | pair | lam => exact m.elim

theorem bit_iff {v} (h : Equiv t (literal v)) : Eval t (.bit b) ↔ v = some b := by
  constructor
  · intro e
    have k := maximal (eq_iff.mp (e.equiv.symm.trans h)).1
    cases v with
    | none => exact (bot_diverges _ k).elim
    | some c => cases k.deterministic (.bit c); rfl
  · rintro rfl
    exact maximal (eq_iff.mp h).2

private theorem fix_truth (f : Body) (c : Term) {v : Option Bool}
    (h : Equiv (f.call c .bot) (literal v)) : Equiv (.fix f c) (literal v) := by
  cases v with
  | none => exact eq_iff.mpr ⟨fix_le f c .bot (eq_iff.mp h).1, .minimal _⟩
  | some b =>
    have grow : Below (f.call c .bot) (f.call c (.fix f c)) :=
      compatible f (.refl _) (.minimal _) (.minimal _)
    exact (maximal (((eq_iff.mp h).2.trans grow).trans (eq_iff.mp (fix_unfold f c)).2)).equiv

private theorem cond_cong (h : Equiv s t) (d e : Term) : Equiv (s.cond d e) (t.cond d e) :=
  eq_iff.mpr ⟨cases_compatible d e .bot .bot (eq_iff.mp h).1 (.refl _),
    cases_compatible d e .bot .bot (eq_iff.mp h).2 (.refl _)⟩

theorem operational {k} (t : Truth k) (ρ : Env k) : Equiv (t.program ρ) (literal (t.value ρ)) := by
  induction t with
  | bottom | bit => exact .refl _
  | here => exact case_beta (.pair _ _) .bot .bot .y .bot .tt
  | up e ih =>
    exact (case_beta (.pair _ _) .bot .bot (.subst e.body .x (.bit true) (.bit true)) .bot .tt).trans (ih ρ.1)
  | cond b x y ib ix iy =>
    refine (cond_cong (ib ρ) (x.program ρ) (y.program ρ)).trans ?_
    change CCL.Equiv _ (literal ((b.value ρ).bind fun t => if t then x.value ρ else y.value ρ))
    cases b.value ρ with
    | none => exact case_bot _ _ _ _ _
    | some v =>
      cases v with
      | true => exact (case_beta (.bit true) _ _ _ _ _).trans (ix ρ)
      | false => exact (case_beta (.bit false) _ _ _ _ _).trans (iy ρ)
  | fix e ih => exact fix_truth (extendBody e.body) (capture ρ) (ih (ρ, none))

theorem order {v w} (l : Equiv s (literal v)) (r : Equiv t (literal w)) :
    Below s t ↔ v = none ∨ v = w := by
  constructor
  · intro h
    cases v with
    | none => exact .inl rfl
    | some b =>
      have e := maximal ((eq_iff.mp l).2.trans h)
      exact .inr ((bit_iff r).mp e).symm
  · rintro (rfl | rfl)
    · exact (eq_iff.mp l).1.trans (.minimal _)
    · exact (eq_iff.mp l).1.trans (eq_iff.mp r).2

end Silmaril.Proofs.Logic.Isabelle.Logics.Computational.Truth
