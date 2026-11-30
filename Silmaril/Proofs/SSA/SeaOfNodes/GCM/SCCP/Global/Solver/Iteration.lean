module

public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Defs
public import Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Thms
import Silmaril.Proofs.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Rank
import Silmaril.Semantics.Dataflow.FiniteHeight.Thms

public section

namespace Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Proofs

open Silmaril.MLIR.Arith (Width)
open Silmaril.MLIR.CF (Cfg)
open Silmaril.MLIR.Pure (Eval OpSignature)
open Silmaril.Semantics.Dataflow.FiniteHeight (HeightBound)
open Values (Facts)

variable {Op : OpSignature} {Label : List Width → Type} {Input Result : List Width}
variable {blocks : List (Target Label)}

private abbrev SupportedState (blocks : List (Target Label)) (input : List Width) :=
  {s : State Label input // Supported blocks s}

private instance : PartialOrder (SupportedState blocks Input) :=
  PartialOrder.lift (fun s => (s.val.marked, s.val.recorded, s.val.entryFacts, s.val.arguments))
    (fun _ _ h => Subtype.ext (state_eq (congrArg Prod.fst h) (congrArg (fun p => p.2.1) h)
      (congrArg (fun p => p.2.2.1) h) (congrArg (fun p => p.2.2.2) h)))

theorem initial_supported : Supported blocks (initial : State Label Input) :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

private instance : OrderBot (SupportedState blocks Input) where
  bot := ⟨initial, initial_supported⟩
  bot_le _ := ⟨fun _ => Bool.false_le _, fun _ _ => Bool.false_le _, bot_le, fun _ => bot_le⟩

private def height (blocks : List (Target Label)) (input : List Width) :
    HeightBound (SupportedState blocks input) where
  rank s := rank blocks s.val
  bound := budget blocks input
  rank_strict := fun a b h => rank_strict a.property b.property h.le (fun eq => h.ne (Subtype.ext eq))
  rank_le s := rank_le_budget s.val

variable [DecidableEq (Target Label)] {cfg : Cfg Op Label Input Result} {evalOp : Eval Op} {seed : Facts Input}

theorem step_supported (state : State Label Input) : Supported blocks (step cfg evalOp blocks seed state) := by
  refine ⟨?_, ?_, ?_⟩
  · intro target absent
    simp [step, absent]
  · intro source absent slot
    simp [step, absent]
  · intro target absent
    simp [step, absent]

private def sweep (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (blocks : List (Target Label)) (seed : Facts Input) :
    SupportedState blocks Input →o SupportedState blocks Input where
  toFun s := ⟨step cfg evalOp blocks seed s.val, step_supported s.val⟩
  monotone' := fun _ _ h => step_mono cfg evalOp blocks seed h

private theorem iterate_val (cfg : Cfg Op Label Input Result) (evalOp : Eval Op)
    (blocks : List (Target Label)) (seed : Facts Input) (n : Nat) :
    ((sweep cfg evalOp blocks seed : SupportedState blocks Input → SupportedState blocks Input)^[n] ⊥).val =
      (step cfg evalOp blocks seed)^[n] initial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact congrArg (step cfg evalOp blocks seed) ih

private theorem solve_val :
    ((height blocks Input).solve (sweep cfg evalOp blocks seed)).val = solve cfg evalOp blocks seed :=
  iterate_val cfg evalOp blocks seed (budget blocks Input)

theorem solve_fixed : step cfg evalOp blocks seed (solve cfg evalOp blocks seed) = solve cfg evalOp blocks seed := by
  rw [← solve_val]
  exact congrArg Subtype.val ((height blocks Input).solve_fixed (sweep cfg evalOp blocks seed))

theorem solve_le {upper : State Label Input} (supported : Supported blocks upper)
    (post : step cfg evalOp blocks seed upper ≤ upper) : solve cfg evalOp blocks seed ≤ upper := by
  rw [← solve_val]
  exact (height blocks Input).solve_le_of_prefixed (upper := ⟨upper, supported⟩)
    (f := sweep cfg evalOp blocks seed) post

end Silmaril.SSA.SeaOfNodes.GCM.SCCP.Global.Solver.Proofs
