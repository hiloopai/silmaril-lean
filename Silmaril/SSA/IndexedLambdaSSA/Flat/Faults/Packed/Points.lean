module

public import Silmaril.SSA.IndexedLambdaSSA.Flat.Faults.Packed.Routing

/-! # Reading packed transfer points and detecting malformed tags -/

@[expose] public section

namespace Silmaril.SSA.IndexedLambdaSSA.Flat.Faults

open Silmaril.Isotope Flat.Infinite
open LambdaSSA.Semantics (Env)
open LambdaSSA.Region (packedExitValue)

universe u v w
variable {Φ : Type u} {α : Type v} {σ : Type w} {b : Nat}

/-- One completed jump, before the outer CFG interprets its label. -/
def JumpAt (instr : Φ → Value α → σ → Value α → σ → Prop) (env : Env α)
    (entry : LambdaSSA.Region Φ) (rows : Fin b → LambdaSSA.Region Φ)
    (s : σ) (x : Point α σ) (j : Nat) (a : Value α) (t : σ) : Prop :=
  At env entry rows s (fun env' body m => LambdaSSA.Semantics.Region.Eval instr env' body m j a t) x

namespace Packed

/-- The first left injection ends the tag. A tail with another shape
is malformed. A syntactically valid tag may still be out of range. -/
def readTag : Value α → Option (Nat × Value α)
  | .inl v => some (0, v)
  | .inr v => (readTag v).map (fun (i, a) => (i + 1, a))
  | _ => none

@[simp] theorem readTag_pack (i : Nat) (a : Value α) :
    readTag (packedExitValue i a) = some (i, a) := by
  induction i with
  | zero => rfl
  | succ _ ih => simp [packedExitValue, readTag, ih]

def decode : Point α σ → Option (Point α σ)
  | .entry => some .entry
  | .block 0 a t => (readTag a).map (fun (i, v) => .block i v t)
  | .block (_ + 1) _ _ => none

@[simp] theorem decode_encode (x : Point α σ) : decode (encode x) = some x := by
  cases x <;> simp [encode, decode]

theorem encode_injective : Function.Injective (encode (α := α) (σ := σ)) := by
  intro x y h
  simpa using congrArg decode h

@[simp] theorem stateAt_encode (s : σ) (x : Point α σ) :
    (encode x).stateAt s = x.stateAt s := by
  cases x <;> rfl

end Packed
end Silmaril.SSA.IndexedLambdaSSA.Flat.Faults
