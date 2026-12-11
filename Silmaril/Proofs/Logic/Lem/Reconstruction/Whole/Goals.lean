module

public import Silmaril.Logic.Lem.Reconstruction.Whole.Goals

public section
namespace Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
open Core Elaboration
variable {P : Profile} {A : Alignment P} {w v : World} {js : List Job}

private theorem code_goals (c : Code w js v) (x : Trees P (eraseCode c)) (h : Trees.Match A (eraseCode c) x) :
    (codeGoals c x h).map GoalTree.claim = c.obligations := by
  induction c with
  | done => rfl
  | install _ _ _ ih | defn _ _ _ _ _ ih => exact ih _ _
  | claim _ _ ih => exact congrArg (List.cons _) (ih _ _)

theorem file_goals {t reg fs out} (c : Files t reg w fs out v) (x : ChainTree P t (eraseFiles c))
    (h : ChainTree.Matches A (eraseFiles c) x) :
    (fileGoals c x h).map GoalTree.claim = c.obligations := by
  induction c with
  | nil => rfl
  | cons a tail ih =>
    simp only [fileGoals, List.map_append, Files.obligations]
    rw [← code_goals a.code x.1.trees h.1]
    simp only [List.map_map, Function.comp_def, GoalTree.map]
    exact congrArg (_ ++ ·) (ih x.2 h.2)

theorem origin (x : GoalTree A v) (N : Interpretation x.claim.origin.frag)
    (μ : x.Meaning N.types) (law : x.LocallyRealized N μ) :
    x.claim.body.sentence.holds N ↔ x.Holds N μ := by
  obtain ⟨⟨k, kind, e, ns, w, b, f⟩, tree, agrees⟩ := x
  cases b <;> rename_i term
  all_goals
    let _ := N.types
    have eq := agrees.emits (c := term.term) rfl
    refine forall_congr' fun δ => forall_congr' fun ρ => ?_
    obtain ⟨_, used, step⟩ := law.2.2 δ
    have sem := tree.eval_emit law.1 law.2.1 step used
    erw [eq] at sem
    exact iff_of_eq (congrArg (· = true) (congrFun sem ρ))

end Silmaril.Logic.Lem.Reconstruction.Whole.Proofs
