module

public import Silmaril.SSA.SelectionDAG.Defs

public section
namespace Silmaril.Proofs.SSA.SelectionDAG
open Silmaril.SSA.Selection Silmaril.SSA.SelectionDAG

theorem eval_select (op : Op) (v : Regs) : MachineOp.eval v op.select = Op.eval v op := by
  cases op with
  | add x y =>
    by_cases h : x = y
    · simp only [Op.select, h, ↓reduceIte, MachineOp.eval, Op.eval]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.mul_two]
    · simp [Op.select, h, MachineOp.eval, Op.eval]

theorem inputs_select (op : Op) (ok : Nat → Bool) :
    (MachineOp.inputs op.select).all ok = (Op.inputs op).all ok := by
  cases op with
  | add x y => by_cases h : x = y <;> simp [Op.select, Op.inputs, MachineOp.inputs, h]

theorem result_select (d : DAG Op) (producer port : Nat) :
    d.select.result? producer port = d.result? producer port := by
  cases producer with
  | zero => rfl
  | succ n =>
    simp only [DAG.result?, DAG.select, List.getElem?_map]
    cases d.nodes[n]? with
    | none => rfl
    | some node => cases node <;> rfl

private theorem check_map (nodes : List (Node Op)) (root : Nat) (glue : Option Nat)
    (i chain : Nat) (words : List Nat) :
    checkFrom MachineOp.inputs root glue i chain words (nodes.map Node.select) =
      checkFrom Op.inputs root glue i chain words nodes := by
  induction nodes generalizing i chain words with
  | nil => rfl
  | cons node ns ih =>
    cases node <;> simp only [List.map_cons, Node.select, checkFrom, inputs_select, ih]

theorem valid_select (d : DAG Op) : selected.check d.select = source.check d :=
  check_map d.nodes d.root d.glue 1 0 []

private theorem eval_map (nodes : List (Node Op)) (s : Regs) (i : Nat) (v out : Regs) :
    evalFrom MachineOp.eval s i v out (nodes.map Node.select) =
      evalFrom Op.eval s i v out nodes := by
  induction nodes generalizing i v out with
  | nil => rfl
  | cons node ns ih =>
    cases node <;> simp only [List.map_cons, Node.select, evalFrom, eval_select, ih]

theorem execute_select (d : DAG Op) (s : Regs) : execute d.select s = eval d s := by
  simp only [execute, eval, DAG.run, DAG.valid, DAG.select, check_map, eval_map]
  rfl

end Silmaril.Proofs.SSA.SelectionDAG
