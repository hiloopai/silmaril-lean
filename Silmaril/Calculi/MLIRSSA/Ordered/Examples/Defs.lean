module

public import Silmaril.Calculi.MLIRSSA.Ordered.Thms

/-! # Forward a same-index load while retaining the store -/

@[expose] public section

namespace Silmaril.MLIRSSA.Ordered.Examples

open Silmaril.MLIR.MemRef (Op ValueType Word wordPorts)
open Silmaril.SSA.RVSDG.MLIR.Graph.Feedback (Operands)

abbrev args (n : Nat) : Row (ValueType n) := [.value .i64, .value .memref, .value .index]

def inputs {n : Nat} (word : Word) (i : Fin n) : Env (memory n) [args n] :=
  (.cons word (.cons .entry (.cons i .nil)), .unit)

def storeArgs (n : Nat) : Operands [args n] (args n) :=
  .cons (.output 0 .head) (.cons (.output 0 (.tail .head)) (.cons (.output 0 (.tail (.tail .head))) .nil))

/-- Store to the only reference. The empty result group still has a group number. -/
def storeThen {n : Nat} {b : Row (ValueType n)} (k : MLIR.MemRef.Block n [args n, []] b) :
    MLIR.MemRef.Block n [args n] b :=
  ⟨.prim .store (storeArgs n) k.val, k.property⟩

/-- The loaded word is in group two. -/
def storeLoad (n : Nat) : MLIR.MemRef.Block n [args n] (wordPorts n) :=
  storeThen ⟨.prim .load (.cons (.output 0 (.tail .head)) (.cons (.output 0 (.tail (.tail .head))) .nil))
    (.yield (.cons (.output (2 : Fin 3) .head) .nil)), trivial⟩

/-- Reuse the input word. Keep the write. -/
def forward (n : Nat) : MLIR.MemRef.Block n [args n] (wordPorts n) :=
  storeThen ⟨.yield (.cons (.output 0 .head) .nil), trivial⟩

def write (n : Nat) : MLIR.MemRef.Block n [args n] [] :=
  storeThen ⟨.yield .nil, trivial⟩

def skip (n : Nat) : MLIR.MemRef.Block n [args n] [] :=
  ⟨.yield .nil, trivial⟩

/-- A separate diagnostic model. Reads fail even when their results
would be unused. This is *not* the standard MemRef semantics. -/
def writeOnly (n : Nat) : Model (Op n) where
  value := MLIR.MemRef.Value n
  State := MLIR.MemRef.Buffer n
  Fault := Unit
  step
    | .load, _, s => .error () s
    | .store, x, s => .ok .nil ((MLIR.MemRef.model n).effect .store x s).2

/-- The loaded result is not used by the terminator. -/
def discardedLoad (n : Nat) : MLIR.MemRef.Block n [args n] [] :=
  storeThen ⟨.prim .load (.cons (.output 0 (.tail .head)) (.cons (.output 0 (.tail (.tail .head))) .nil))
    (.yield .nil), trivial⟩

def arm (n : Nat) : Fin 3 → MLIR.MemRef.Block n [args n] []
  | 0 => skip n
  | 1 => write n
  | _ => discardedLoad n

abbrev switchArgs (n : Nat) : Row (ValueType n) := .control 3 :: args n

def switchInputs {n : Nat} (j : Fin 3) (word : Word) (i : Fin n) :
    Env (writeOnly n) [switchArgs n] :=
  (.cons ⟨j⟩ (inputs word i).1, .unit)

/-- A zero-result switch over three isolated, zero-result bodies. -/
def branch (n : Nat) : Block (Op n) [switchArgs n] [] :=
  let w : Operands [switchArgs n] (switchArgs n) :=
    .cons (.output 0 .head) (.cons (.output 0 (.tail .head))
      (.cons (.output 0 (.tail (.tail .head))) (.cons (.output 0 (.tail (.tail (.tail .head)))) .nil)))
  ⟨.choose (extra := 1) w (fun i => (arm n i).val) (.yield .nil),
    ⟨fun i => (ofStraight (arm n i)).property, trivial⟩⟩

end Silmaril.MLIRSSA.Ordered.Examples
