module

public import Silmaril.Semantics.MaurerSemantics.Defs
import Silmaril.Semantics.MaurerWP.Thms

public section

namespace Silmaril.Semantics.MaurerSemantics.Proofs

open MaurerWP Operational
variable {α σ : Type*} (m : Model α σ)

theorem next_correct (c : Config α σ) (a : α) (d : Config α σ) :
    (a, d) ∈ next m c ↔ (lts m).Tr c a d := by
  obtain ⟨w, s⟩ := c
  obtain ⟨v, t⟩ := d
  cases w with
  | nil => simp [next, lts]
  | cons b w =>
    cases h : m b s <;> simp [next, lts, h] <;> grind

theorem mTr_iff (w p q : List α) (s t : σ) :
    (lts m).MTr (w, s) p (q, t) ↔ w = p ++ q ∧ run m p s = some t := by
  induction p generalizing w s with
  | nil => simp
  | cons a p ih =>
    rw [Cslib.LTS.MTr.cons_iff, run_cons_some]
    constructor
    · rintro ⟨⟨v, x⟩, ⟨rfl, first⟩, rest⟩
      obtain ⟨rfl, last⟩ := (ih v x).mp rest
      exact ⟨rfl, x, first, last⟩
    · rintro ⟨rfl, x, first, last⟩
      exact ⟨(p ++ q, x), ⟨rfl, first⟩, (ih _ _).mpr ⟨rfl, last⟩⟩

theorem reach_iff (w q : List α) (s t : σ) :
    (smallStep m).toOpSem.Reach (w, s) (q, t) ↔
      ∃ p, w = p ++ q ∧ run m p s = some t := by
  change Relation.ReflTransGen (lts m).UnlabelledTr _ _ ↔ _
  rw [Cslib.LTS.reflTransGen_unlabelledTr_iff]
  exact exists_congr fun p => mTr_iff m w p q s t

theorem may_iff (w : List α) (s : σ) (o : Outcome σ) :
    (smallStep m).toOpSem.May (w, s) o ↔ ∃ t, run m w s = some t ∧ o = .returned t := by
  constructor
  · rintro ⟨⟨q, t⟩, path, rfl, rfl⟩
    obtain ⟨p, rfl, h⟩ := (reach_iff m w [] s t).mp path
    exact ⟨t, by simpa using h, rfl⟩
  · rintro ⟨t, h, rfl⟩
    exact ⟨([], t), (reach_iff m w [] s t).mpr ⟨w, by simp, h⟩, rfl, rfl⟩

theorem first_undefined (w : List α) (s : σ) :
    run m w s = none ↔
      ∃ p a q t, w = p ++ a :: q ∧ run m p s = some t ∧ m a t = none := by
  constructor
  · induction w generalizing s with
    | nil => simp
    | cons b w ih =>
      intro h
      cases first : m b s with
      | none => exact ⟨[], b, w, s, rfl, rfl, first⟩
      | some x =>
        obtain ⟨p, a, q, t, rfl, path, bad⟩ := ih x (by simpa [run_cons, first] using h)
        exact ⟨b :: p, a, q, t, rfl, by simp [run_cons, first, path], bad⟩
  · rintro ⟨p, a, q, t, rfl, path, bad⟩
    simp [run_append, run_cons, path, bad]

theorem ub_iff (w : List α) (s : σ) :
    (smallStep m).UBReachable (w, s) ↔ run m w s = none := by
  rw [first_undefined]
  constructor
  · rintro ⟨⟨v, t⟩, path, a, q, rfl, bad⟩
    obtain ⟨p, h, r⟩ := (reach_iff m w (a :: q) s t).mp path
    exact ⟨p, a, q, t, h, r, bad⟩
  · rintro ⟨p, a, q, t, h, r, bad⟩
    exact ⟨(a :: q, t), (reach_iff m _ _ _ _).mpr ⟨p, h, r⟩, a, q, rfl, bad⟩

theorem not_diverges (w : List α) (s : σ) :
    ¬ (smallStep m).toOpSem.Diverges (w, s) := by
  induction w generalizing s with
  | nil =>
    intro h
    obtain ⟨_, ⟨_, impossible, _⟩, _⟩ := InfiniteTrace.unfold h
    cases impossible
  | cons a w ih =>
    intro h
    obtain ⟨⟨q, t⟩, ⟨b, eq, _⟩, tail⟩ := InfiniteTrace.unfold h
    obtain ⟨_, rfl⟩ := List.cons.inj eq
    exact ih t tail

theorem detFrom (c : Config α σ) : (smallStep m).toOpSem.DetFrom c := by
  intro d _
  constructor
  · rintro ⟨p, s⟩ ⟨q, t⟩ ⟨a, hw, hs⟩ ⟨b, hw', ht⟩
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hw.symm.trans hw')
    exact Prod.ext rfl (Option.some.inj (hs.symm.trans ht))
  · rintro _ _ ⟨_, rfl⟩ ⟨_, rfl⟩
    rfl

theorem not_stuck (w : List α) (s : σ) : ¬ (smallStep m).Stuck (w, s) := by
  rintro ⟨ok, normal, unobserved⟩
  cases w with
  | nil => exact unobserved (.returned s) ⟨rfl, rfl⟩
  | cons a w =>
    cases h : m a s with
    | none => exact ok ⟨a, w, rfl, h⟩
    | some t => exact normal (w, t) ⟨a, rfl, h⟩

theorem safeRefines_iff (n : Model α σ) :
    (smallStep n).SafeRefines (smallStep m) ↔ Submodel m n := by
  constructor
  · intro ref a s t h
    have safe : (smallStep m).SafeAt ([a], s) := by simp [WithUB.SafeAt, ub_iff, h]
    obtain ⟨ok, incl⟩ := ref safe
    cases e : n a s with
    | none => exact (ok ((ub_iff n _ _).mpr (by simp [e]))).elim
    | some x =>
      have ret := incl ((may_iff n [a] s (.returned x)).mpr ⟨x, by simp [e], rfl⟩)
      simpa [may_iff, h] using ret
  · rintro h ⟨w, s⟩ safe
    cases e : run m w s with
    | none => exact (safe ((ub_iff m w s).mpr e)).elim
    | some t =>
      have r := h.run e
      refine ⟨by simp [WithUB.SafeAt, ub_iff, r], ?_⟩
      intro o
      simp [may_iff, e, r]

end Silmaril.Semantics.MaurerSemantics.Proofs
