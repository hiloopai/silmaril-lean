module

public import Silmaril.Calculi.ForspCategory.Examples.Defs

public section
namespace Silmaril.Calculi.ForspCategory.Examples.Proofs

open Forsp ForspTyped

theorem quote_literal (A : Signature) (d : A.D) :
    Valid (.eq (Program.quote (.data d)) (literal A d)) := by
  apply (valid_eq_iff _ _).mpr
  intro M
  rw [Model.meaning, rename_quote, denote_quote]
  change Partial.push (.data (M.names.map.data d)) =
    denote M.rules M.spec (literal _ (M.names.map.data d))
  exact (denote_literal M.rules M.spec _ _ rfl).symm

theorem computed : Runs rules Replies 9 ((invoke.seq suffix).start initial) (.done finalState) := by
  refine .step (.resolve (by decide) rfl) ?_
  refine .step (.compute .compute) ?_
  refine .step (.resolve (by decide) rfl) ?_
  refine .step .call ?_
  refine .step (.literal rfl) ?_
  exact .step .ret (.step .ret (.step .quote (.done .done)))

theorem diverges : Diverges rules Replies ((invoke.seq suffix).start initial) := by
  let forcing : ListConfig Bool Nat Bool Nat := ⟨.force (.prim true) suffix.body, initial, []⟩
  refine ⟨fun n => match n with
    | 0 => (invoke.seq suffix).start initial
    | _ + 1 => forcing, rfl, ?_⟩
  intro n
  cases n with
  | zero => exact .resolve (by decide) rfl
  | succ _ => exact .force .repeat

theorem may_block :
    ∃ c, Runs rules Replies 2 ((invoke.seq suffix).start initial) (.more c) ∧
      Stuck rules Replies c := by
  refine ⟨⟨.force (.prim false) suffix.body, initial, []⟩,
    .step (.resolve (by decide) rfl) (.step (.force .block) .zero), ?_⟩
  apply stuck_iff.mpr
  exact ⟨false, _, rfl, fun ⟨_, h⟩ => by cases h⟩

theorem projected_not_congruence :
    projected.Sat (.eq Program.skip (suffix.seq suffix)) ∧
      ¬ projected.Sat (.eq (Program.skip.seq suffix) ((suffix.seq suffix).seq suffix)) := by
  simp only [Model.sat_eq_iff, projected, Model.meaning_concrete, Program.skip_seq,
    denote_seq, suffix, denote_quote, denote_skip]
  simp [funext_iff, Model.concrete, singletonStack, View.observe, Partial.seq, Partial.after,
    Partial.push, Partial.pureT, initial]

end Silmaril.Calculi.ForspCategory.Examples.Proofs
