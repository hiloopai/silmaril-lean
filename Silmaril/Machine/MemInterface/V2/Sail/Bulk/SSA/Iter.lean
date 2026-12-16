module

public import Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Thms
public import Silmaril.SSA.Krishnaswami.Iter.Syntax.Defs

/-!
# Bulk calls in Neel Krishnaswami's intrinsically typed λ_iter

Pointers and counts are distinct sorts before erasure to Sail bitvectors.
The source call must have the impure effect. Readback accepts variables,
pairs and effectful applications only.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Iter

open Silmaril.Isotope (Value)
open Silmaril.Isotope.LambdaSSA
open Silmaril.Isotope.LambdaSSA.Semantics
open Silmaril.Sail.BitVec (Atom Width)

inductive SortName where
  | ptr | count | int32

def operandSort : Kind → SortName
  | .memset => .int32
  | _ => .ptr

abbrev sig (m : Mask) : _root_.SSA.Sig where
  Base := SortName
  POp := Empty
  EOp := Prim m
  psrc := Empty.elim
  ptrg := Empty.elim
  esrc k := .prod (.base .ptr) (.prod (.base (operandSort k.val)) (.base .count))
  etrg _ := .base .ptr

variable {m : Mask} {Φ : Type}

abbrev context (k : Prim m) : _root_.SSA.Ctx (sig m) :=
  [.base .ptr, .base (operandSort k.val), .base .count]

def call (k : Prim m) : _root_.SSA.Tm (sig m) .imp (context k) (.base .ptr) :=
  .eop k (.pair (.var .z) (.pair (.var (.s .z)) (.var (.s (.s .z)))))

def index {Γ : _root_.SSA.Ctx (sig m)} {A : (sig m).Ty} :
    _root_.SSA.Var (S := sig m) Γ A → Nat
  | .z => 0
  | .s v => index v + 1

def readback {ε : _root_.SSA.Eff} {Γ : _root_.SSA.Ctx (sig m)} {A : (sig m).Ty} :
    _root_.SSA.Tm (sig m) ε Γ A → Option (Tm (Φ ⊕ Prim m))
  | .var v => some (.var (index v))
  | .pair a b => do return .pair (← readback a) (← readback b)
  | .eop k a => (readback a).map (.op (.inr k))
  | _ => none

theorem readback_call (k : Prim m) :
    readback (Φ := Φ) (call k) = some (lower k 0 1 2) := rfl

theorem call_typed (base : HasTy Φ (Ty Width)) (k : Prim m) :
    letI := typing base m
    ∃ term, readback (Φ := Φ) (call k) = some term ∧
      Tm.HasType [Ty.base word, .base (middle k.val), .base word] term (.base word) :=
  ⟨_, readback_call k, hasType base k rfl rfl rfl⟩

def env (k : Kind) (d : BitVec 64) (x : BitVec (middle k).val) (n : BitVec 64) : Env Atom
  | 0 => .atom ⟨word, d⟩
  | 1 => .atom ⟨middle k, x⟩
  | 2 => .atom ⟨word, n⟩
  | _ => .unit

/-- Exact normal evaluations of the erased intrinsic application. -/
theorem call_iff {I : Interface.{0, 0}} {T E α : Type}
    (M : Extension.Model I T E) (p : Port T M.State α) (base : Instr Φ M.State)
    (t : T) (k : Prim m) (d : BitVec 64) (x : BitVec (middle k.val).val) (n : BitVec 64)
    (s u : M.State) (v : Value Atom) :
    (∃ term, readback (call k) = some term ∧
      Tm.Eval (instr (attach m M p) t base) (env k.val d x n) term s v u) ↔
      p.loop t (request k d x n).val s = some (.ok d.toNat, u) ∧ v = result d.toNat := by
  simp only [readback_call, Option.some.injEq, exists_eq_left']
  erw [eval_loop M p t base k, decode_args k d x n]
  simp [request]

end Silmaril.Machine.MemInterface.V2.Sail.Bulk.SSA.Iter
