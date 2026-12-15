module

public import Silmaril.Wasm.Execution.ForthEngine.Step.Defs

/-! # Returning imported i32 results to the private Forth stack -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Builtin.Write

/-- The first output replaces the deepest input. Slot indices start at zero. -/
def slot (inputs i : Nat) : Step.Term :=
  .bin .add (Step.back Step.sp (BitVec.ofNat 32 inputs)) (.const (BitVec.ofNat 32 i))

/-- Wasm leaves its last result on top. Save that cell in scratch local zero
while computing its address, then store it and continue towards the base.
The stack pointer retains its old value throughout. -/
def emit (inputs : Nat) : Nat → Expr
  | 0 => []
  | i + 1 => [.localSet ⟨0⟩] ++ (Step.Dest.slot .data (slot inputs i)).emit ++
      [.localGet ⟨0⟩, Step.store32] ++ emit inputs i

/-- Pair the top-first results with descending slot indices. -/
def writes (base : Cell) (ys : List Cell) : List (Loc × Cell) :=
  ys.zipWith (fun y i => (.slot .data (base + BitVec.ofNat 32 i), y))
    (List.range ys.length).reverse

theorem writes_cons (base y : Cell) (ys : List Cell) :
    writes base (y :: ys) =
      (.slot .data (base + BitVec.ofNat 32 ys.length), y) :: writes base ys := by
  simp [writes, List.range_succ]

/-- Write a top-first list above the untouched prefix of depth `base`. -/
def apply (base : Cell) (im : Image) (ys : List Cell) : Image :=
  Step.applyWrites im (writes base ys)

theorem apply_cons (base : Cell) (im : Image) (y : Cell) (ys : List Cell) :
    apply base im (y :: ys) = apply base (im.put (.slot .data (base + BitVec.ofNat 32 ys.length)) y) ys := by
  rw [apply, writes_cons]
  rfl

end Silmaril.Wasm.Execution.ForthEngine.Builtin.Write
