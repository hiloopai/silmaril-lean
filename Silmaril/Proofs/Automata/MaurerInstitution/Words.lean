module

public import Silmaril.Automata.MaurerInstitution.Defs

public section

namespace Silmaril.Proofs.Automata.MaurerInstitution

open CategoryTheory Silmaril.Automata.MaurerInstitution Silmaril.Semantics

variable {R T : Type} {A B : Sig}

theorem run_fst (M : Model R A) (w : List A.base.Lb) (s : M.S) :
    (M.run w s).map Prod.fst = MaurerWP.run M.step w s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases e : M.step a s with
    | none => simp [Model.run, MaurerWP.run, e]
    | some t => simp [Model.run, MaurerWP.run, e, ← ih, Option.map_map, Function.comp_def]

theorem run_reduct (f : A ⟶ B) (M : Model R B) (w : List A.base.Lb) (s : M.S) :
    (M.reduct f).run w s = M.run (w.map f.base.lb) s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, Model.run, ih]
    rfl

theorem run_observe (g : T → R) (M : Model T A) (w : List A.base.Lb) (s : M.S) :
    (M.observe g).run w s = (M.run w s).map (fun z => (z.1, z.2.map g)) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [Model.run, ih]
    cases M.step a s <;> simp [Option.map_map, Function.comp_def]

theorem run_mono (M : Model R A) {n : MaurerWP.Model A.base.Lb M.S}
    (h : MaurerWP.Submodel M.step n) (w : List A.base.Lb) (s : M.S) (z : M.S × List R)
    (r : M.run w s = some z) : ({ M with step := n } : Model R A).run w s = some z := by
  induction w generalizing s z with
  | nil => exact r
  | cons a w ih =>
    simp only [Model.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at r ⊢
    obtain ⟨t, e, y, b, c⟩ := r
    exact ⟨t, h a s t e, y, ih t y b, c⟩

theorem run_append (M : Model R A) (v w : List A.base.Lb) (s t u : M.S) (xs ys : List R)
    (h : M.run v s = some (t, xs)) (k : M.run w t = some (u, ys)) :
    M.run (v ++ w) s = some (u, xs ++ ys) := by
  induction v generalizing s xs with
  | nil =>
    simp only [Model.run, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact k
  | cons a v ih =>
    simp only [Model.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨b, e, ⟨t', zs⟩, r, c⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj c
    simp [Model.run, e, ih b zs r]

theorem sat_pull (g : T → R) (M : Model T A) (φ : Sen R A) :
    Sat M (φ.pull g) ↔ Sat (M.observe g) φ := by
  cases φ with
  | lts => rfl
  | check p w k q =>
    simp only [Sen.pull, Sat, run_observe, Option.map_eq_some_iff]
    constructor
    · intro h s hp
      obtain ⟨t, rs, r, hk, hq⟩ := h s hp
      exact ⟨t, rs.map g, ⟨(t, rs), r, rfl⟩, hk, hq⟩
    · intro h s hp
      obtain ⟨_, _, ⟨⟨t, rs⟩, r, e⟩, hk, hq⟩ := h s hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨t, rs, r, hk, hq⟩

end Silmaril.Proofs.Automata.MaurerInstitution
