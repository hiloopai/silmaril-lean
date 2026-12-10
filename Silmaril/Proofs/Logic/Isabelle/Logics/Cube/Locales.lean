module

public import Silmaril.Logic.Isabelle.Logics.Cube.Defs

public section

namespace Silmaril.Proofs.Logic.Isabelle.Logics.Cube

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.Cube
open Silmaril.Calculi.LambdaCube

private theorem clause_inj (ps qs : List Judgment) (j k : Judgment)
    (e : (Ground.clause sentence ps j).val = (Ground.clause sentence qs k).val) :
    ps = qs ∧ j = k := by
  induction ps generalizing qs with
  | nil =>
    cases qs with
    | nil => exact ⟨rfl, Ground.sentence_injective code (Subtype.ext e)⟩
    | cons => cases e
  | cons x ps ih =>
    cases qs with
    | nil => cases e
    | cons y qs =>
      obtain ⟨a, b⟩ := Silmaril.Logic.Isabelle.Pure.Formula.imp.inj e
      obtain ⟨rfl, rfl⟩ := ih qs b
      exact ⟨congrArg (· :: ps) (Ground.sentence_injective code (Subtype.ext a)), rfl⟩

variable {c d : Corner} {p q : Profile}

private theorem lift_step (h : presentation c p ≤ presentation d q) {r ps j}
    (g : Step c p r ps j) : ∃ r', Step d q r' ps j := by
  have hx : Ground.clause sentence ps j ∈ (presentation c p).obj Ground.signature :=
    ⟨le_rfl, r, ps, j, g, rfl⟩
  obtain ⟨_, k, qs, z, hz, e⟩ := h _ hx
  obtain ⟨rfl, rfl⟩ := clause_inj ps qs j z e
  exact ⟨k, hz⟩

private theorem lift_product (h : presentation c p ≤ presentation d q) {s t : CubeSort}
    (g : c.specification.Rule s t t) : d.specification.Rule s t t := by
  have inspect {r ps j} (hs : Step d q r ps j)
      (e : ps = [.typing [] (.sort .star) (.sort s), .typing [.sort .star] (.var 0) (.sort t)]) :
      d.specification.Rule s t t := by
    cases hs <;> simp_all
    all_goals grind
  obtain ⟨_, hs⟩ := lift_step h (Step.pi (Γ := []) (A := .sort .star) (B := .var 0) g)
  exact inspect hs rfl

theorem reflects_corners (h : presentation c p ≤ presentation d q) : c ≤ d := by
  have bs := lift_product h (s := .box) (t := .star)
  have bb := lift_product h (s := .box) (t := .box)
  have sb := lift_product h (s := .star) (t := .box)
  simp [Corner.specification] at bs bb sb
  exact ⟨bs, bb, sb⟩

theorem reflects_profile (h : presentation c p ≤ presentation d q) (hp : p = .source) :
    q = .source := by
  have inspect {r ps j} (s : Step d q r ps j)
      (e : ps = [.typing [] (.sort .star) (.sort .box), .beta (.sort .star) expansion]) :
      q = .source := by
    cases s <;> simp_all
  obtain ⟨_, hs⟩ := lift_step h (Step.rewriteTerm (Γ := []) (t := .sort .star) (A := .sort .box)
    (u := expansion) hp)
  exact inspect hs rfl

end Silmaril.Proofs.Logic.Isabelle.Logics.Cube
