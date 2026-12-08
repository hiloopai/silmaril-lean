module

public import Silmaril.Formats.JsonSchema.MaslBundle.Defs
import Silmaril.Proofs.Formats.JsonSchema.Eval

/-! DRISL links and AT JSON links are disjoint. -/

@[expose] public section

namespace Silmaril.Proofs.Formats.JsonSchema.MaslBundle

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl
open Silmaril.Formats.JsonSchema.MaslBundle

theorem cidLink_jsonLink_disjoint {Link : Type} [DecidableEq Link] (doc : Document)
    (v : Value Link) :
    ¬ (Decides (dialect Link) doc cidLink v true ∧ Decides (dialect Link) doc jsonLink v true) := by
  rintro ⟨⟨n, hn⟩, ⟨m, hm⟩⟩
  have hn' := Silmaril.Proofs.Formats.JsonSchema.eval_mono _ doc (Nat.le_max_left n m) hn
  have hm' := Silmaril.Proofs.Formats.JsonSchema.eval_mono _ doc (Nat.le_max_right n m) hm
  generalize max n m = k at hn' hm'
  cases k with
  | zero => exact absurd hn' (by simp [eval, evalWith])
  | succ k =>
    cases v with
    | leaf x =>
      cases x with
      | link c =>
        revert hm'
        simp [jsonLink, eval, evalWith, stepWith, plan, Plan.runWith, Plan.const, Verdict.early,
          Verdict.countEarly, Inst.hasType, MaslBundle.dialect, Dasl.dialect]
      | bytes b =>
        revert hn'
        simp [cidLink, eval, evalWith, stepWith, plan, Plan.runWith, Plan.const, Verdict.early,
          Verdict.countEarly, Inst.hasType, MaslBundle.dialect, Dasl.dialect]
    | _ =>
      revert hn'
      simp [cidLink, eval, evalWith, stepWith, plan, Plan.runWith, Plan.const, Verdict.early,
        Verdict.countEarly, Inst.hasType, MaslBundle.dialect, Dasl.dialect]

end Silmaril.Proofs.Formats.JsonSchema.MaslBundle
