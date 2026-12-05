module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Defs
public import Silmaril.Logic.ACL2.Standard.FixedLayout.Thms
import Silmaril.Logic.ACL2.Translated.Guards.Thms
import Silmaril.Proofs.Logic.ACL2.Translated.StobjFlowMv

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

variable {S : Signature} (M : Interpretation S) (G : GuardTable S) (T : FlowTable S)
  (stobjs : List Name) (recognizer : Name → Object → Bool)

/-- A term whose returns all match the multiple-value signature `outs`, run by guarded execution
from recognized stobjs, returns a matching value whenever execution succeeds. -/
theorem guarded_mv (law : TableLaw M G T recognizer) (outs : List (Option Name)) {scope : List Name}
    {raw : Raw} {c : Checked S scope raw} {env : Fin scope.length → Object} {value : Object}
    (flows : flowMv stobjs T outs c = true) (recognized : Recognized stobjs recognizer env)
    (runs : guarded M G env c = some value) : MvResult recognizer outs value :=
  Proofs.Logic.ACL2.Translated.StobjFlow.flowMv_sound M G T stobjs recognizer law outs c env value flows
    recognized runs

/-- The multiple-value state-return contract: with satisfied guard obligations, guarded execution
succeeds with the total logical value, which matches `outs`. -/
theorem mv_contract (law : TableLaw M G T recognizer) (outs : List (Option Name)) {scope : List Name}
    {raw : Raw} {c : Checked S scope raw} {env : Fin scope.length → Object}
    (flows : flowMv stobjs T outs c = true) (recognized : Recognized stobjs recognizer env)
    (obligations : obligation M G env c = true) :
    guarded M G env c = some (c.eval M env) ∧ MvResult recognizer outs (c.eval M env) :=
  have runs := guarded_of_obligation M G c env obligations
  ⟨runs, guarded_mv M G T stobjs recognizer law outs flows recognized runs⟩

/-- In a matching value, ACL2's `(mv-nth i v)` at a stobj position is a recognized stobj. -/
theorem mvNth_recognized {outs : List (Option Name)} {value : Object}
    (result : MvResult recognizer outs value) (i : Nat) {s : Name} (h : outs[i]? = some (some s)) :
    recognizer s ((Object.integer i).mvNth value) = true := by
  rw [Object.mvNth_eq_readAt, Object.natRank_integer, Int.toNat_natCast]
  induction outs generalizing i value with
  | nil => simp at h
  | cons expected rest ih =>
    obtain ⟨head, tail, rfl, here, there⟩ := result
    cases i with
    | zero => exact here s (by simpa using h)
    | succ i => exact ih there i (by simpa using h)

end Silmaril.Logic.ACL2.Translated.StobjFlow
