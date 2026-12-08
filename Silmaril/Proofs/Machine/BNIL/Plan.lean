module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan
open VeIRCore

abbrev Heap := Nat → Option UInt64

def Heap.put (h : Heap) (i : Nat) (v : UInt64) : Heap :=
  fun j => if j = i then some v else h j

def Scalar.eval {w : Width} (h : Heap) : Scalar w → Except String UInt64
  | .lit w v => return mask w.bits v
  | @bin w op a b => do evalBin op w (← a.eval h) (← b.eval h)
  | @cmp w pred a b => do return truth (evalPred pred w (← a.eval h) (← b.eval h))
  | .mux c a b => do
    let bit ← c.eval h
    let x ← a.eval h
    let y ← b.eval h
    return if bit != 0 then x else y
  | @resize src dst signed arg => do
    let v ← arg.eval h
    return if src.bits = dst.bits then v else
      if dst.bits < src.bits then mask dst.bits v else
      if signed then mask dst.bits (signExtend src.bits v) else v
  | .read addr => do
    let i ← addr.eval h
    let some v := h i.toNat | throw "uninitialized arena cell"
    return v

inductive Outcome where
  | jump (dest : String) (heap : Heap)
  | ret (words : List UInt64)

def evalWrites (size : Nat) (h : Heap) (out : Heap) : List Write → Except String Heap
  | [] => .ok out
  | (a, v) :: rest => do
    let i ← a.eval h
    let x ← v.eval h
    unless i.toNat < size do throw "write out of bounds"
    evalWrites size h (out.put i.toNat x) rest

def Exit.eval (size : Nat) (h : Heap) : Exit → Except String Outcome
  | .jump writes dest => do return .jump dest (← evalWrites size h h writes)
  | .test cond yes no => do return .jump (if (← cond.eval h) != 0 then yes else no) h
  | .ret words => do return .ret (← words.mapM (Scalar.eval h))

end Silmaril.Machine.BNIL.VeIR.Plan

namespace Silmaril.Proofs.Machine.BNIL.Simulation
open Silmaril.Machine.BNIL VeIR.Plan

def Locals (h : Heap) (base : Nat) (vars : Array (Option UInt64)) : Prop :=
  ∀ i, i < vars.size → ∃ v,
    h (valSlot base i) = some v ∧
    h (initSlot base i) = some (truth vars[i]!.isSome) ∧
    (∀ x, vars[i]! = some x → v = x)

def Unchanged (h h' : Heap) (lo hi : Nat) : Prop :=
  ∀ i, i < lo ∨ hi ≤ i → h' i = h i

theorem mask64_eq (v : UInt64) : mask 64 v = v := by
  change v &&& (~~~(0 : UInt64)) = v
  simp

theorem toNat_word {i : Nat} (hi : i < 2^64) : i.toUInt64.toNat = i := by
  change (UInt64.ofNat i).toNat = i
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hi]

theorem eval_num (h : Heap) (i : Nat) : (num i).eval h = .ok i.toUInt64 := by
  simp [num, Scalar.eval, VeIRCore.w64, mask64_eq, pure, Except.pure]

theorem eval_cell {h : Heap} {i : Nat} {v : UInt64} (hi : i < 2^64)
    (hv : h i = some v) : (cell i).eval h = .ok v := by
  simp [cell, Scalar.eval, eval_num, toNat_word hi, hv, bind, Except.bind]
  rfl

theorem evalWrites_append (size : Nat) (h out : Heap) (xs ys : List Write) :
    evalWrites size h out (xs ++ ys) =
      (evalWrites size h out xs >>= fun next => evalWrites size h next ys) := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,v⟩ := x
    simp only [List.cons_append, evalWrites, bind_assoc, ih]
    congr 1
    funext i
    congr 1
    funext x
    split <;> rfl

theorem Unchanged.trans {a b c : Heap} {lo hi : Nat} (ab : Unchanged a b lo hi)
    (bc : Unchanged b c lo hi) : Unchanged a c lo hi :=
  fun i hi => (bc i hi).trans (ab i hi)

end Silmaril.Proofs.Machine.BNIL.Simulation
