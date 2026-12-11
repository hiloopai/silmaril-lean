module

public import Silmaril.Calculi.ForspControlCategory.Ports.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Normalization.Operational.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Capture.Defs
public import Silmaril.SSA.Isotope.LambdaSSA.InstructionMap.Thms
public import Silmaril.SSA.Isotope.LambdaSSA.Semantics.ITree.Lift.Defs

/-! # Compiling the open positional normalization of a named cyclic graph -/

@[expose] public section
namespace Silmaril.Calculi.ForspControlCategory.Normalized

open ForspControl Silmaril.Isotope Silmaril.Isotope.Bridge
open NamedFlat.Normalization (May transitions)
open LambdaSSA.Semantics (Env)
open LambdaSSA.Semantics.Erasure (Primitive)
open Silmaril.SSA.LambdaRTL (CFG)

universe u v w
variable {α σ V K : Type u} {F : Type v} {τ : Type w} {A Φ : Type} {n : Nat}

/-- Decode one input record and run the original region. Its external
labels remain separate until the Forsp compiler tags the result. -/
def emit (ops : F → Φ) (ctx : BoundCtx τ n) (r : LambdaSSA.Region F) : Program A Φ :=
  compileEntry ((r.packInputsDestructure ctx.toList).mapInstr ops)

/-- Version, elaborate and emit. Failed elaboration produces no program. -/
def compile? [DecidableEq V] [DecidableEq K] (ops : F → Φ) (g : CFG V K F)
    (exits : List K) (names : Fin n → V) (ctx : BoundCtx τ n) : Option (Program A Φ) :=
  (NamedFlat.compile g exits names).map fun code => emit ops ctx code.erase

/-- The typed normalization model may live in a larger universe than the
machine. Only atoms, primitive state and opcodes need small representations.
Register names and labels never enter the target alphabet. -/
structure Encoding (α σ : Type u) (F : Type v) where
  Atom : Type
  State : Type
  Op : Type
  atom : α ≃ Atom
  world : σ ≃ State
  opcode : F ≃ Op

namespace Encoding

def identity (A W Φ : Type) : Encoding A W Φ :=
  ⟨A, W, Φ, .refl A, .refl W, .refl Φ⟩

variable (E : Encoding α σ F)

def value : Value α ≃ Value E.Atom where
  toFun := Value.map E.atom
  invFun := Value.map E.atom.symm
  left_inv x := by induction x <;> simp [Value.map, *]
  right_inv x := by induction x <;> simp [Value.map, *]

/-- Interpret only the original primitive operations. Mutable register
updates have already been compiled to lexical bindings and block arguments. -/
def instr (raw : Primitive (May σ) F α) : Instr E.Atom E.Op E.State :=
  fun f x s y t => transitions raw (E.opcode.symm f) (E.value.symm x)
    (E.world.symm s) (E.value.symm y) (E.world.symm t)

def packet (n : Nat) (env : Env α) : Value E.Atom :=
  E.value (NamedFlat.Capture.packEnv n env)

def start (n : Nat) (env : Env α) (xs : Code E.Atom E.Op) (s : σ) : Store E.Atom E.Op E.State :=
  ⟨library, box (E.packet n env) :: xs, E.world s⟩

def finish (xs : Code E.Atom E.Op) (k : Nat) (x : Value α) (t : σ) : Store E.Atom E.Op E.State :=
  ⟨library, box (transfer k (E.value x)) :: xs, E.world t⟩

end Encoding
end Silmaril.Calculi.ForspControlCategory.Normalized
