module

public import Silmaril.Calculi.MLIRSSA.Ordered.Execution
public import Silmaril.SSA.MLIR.MemRef.Thms

/-! # Reuse existing total state transformers without adding faults -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered

open Silmaril.SSA.RVSDG (Dialect Tuple)
open Silmaril.SSA.RVSDG.OrderedRuntime.Structured (Values)

variable {V : Type} {D : Dialect.{0,0} V PUnit}

def ofState (value : V → Type) (σ : Type)
    (step : ∀ {a b}, D a b → Tuple (Values value) a → StateM σ (Tuple (Values value) b)) :
    Model D where
  value := value
  State := σ
  Fault := Empty
  step op x s :=
    let result := step op x s
    .ok result.1 result.2

/-- One initialized rank-one i64 buffer. Indices are already in bounds. -/
def memory (cells : Nat) : Model (MLIR.MemRef.Op cells) :=
  ofState (MLIR.MemRef.Value cells) (MLIR.MemRef.Buffer cells) (MLIR.MemRef.model cells).effect

def lowerMemory {cells : Nat} {g : Scope (MLIR.MemRef.ValueType cells)}
    {b : Row (MLIR.MemRef.ValueType cells)} (c : MLIR.MemRef.Block cells g b) :
    Program (MLIR.MemRef.Op cells) g b :=
  lower (ofStraight c)

open Silmaril.SSA.RVSDG.NestedTheta.Institution

/-- Specialize the ordered switch semantics to the existing stateless dialect. -/
def stateless {A : Stateless.Signature.{0,0} V} (m : Stateless.Model.{0,0,0} A) : Model A.pure where
  value := m.value
  State := Unit
  Fault := Empty
  step f x _ := .ok (m.run f x) ()

end Silmaril.MLIRSSA.Ordered
