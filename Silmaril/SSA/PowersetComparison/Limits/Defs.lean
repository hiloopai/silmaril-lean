module

public import Silmaril.SSA.PowersetComparison.Reserve.Thms

/-! Loop-free counterexample to C2 of Neel Krishnaswami's powerset note,
§7.4. The allocator returns an observable address. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace Silmaril.SSA.PowersetComparison.Bit

open _root_.SSA CategoryTheory AssertionPowerset HeapTheory

/-- Two infinite classes of addresses, distinguished by a pure instruction. -/
abbrev Loc := ℕ × Bool

def color (negate : Bool) (l : Loc) : Bool := if negate then !l.2 else l.2

abbrev data : Data where
  Base := Bool
  loc := false
  val := true
  base
    | true => Bool
    | false => Loc
  POp := Bool
  src _ := .base false
  trg _ := .base true
  pop n := ↾color n

abbrev ctx : Ctx data.sig := [.base true]
abbrev out : data.sig.LTy := .arr (.base true)

/-- Allocate a temporary, free it and return its class or its complement. -/
def code (n : Bool) : Reg data.sig ctx out :=
  .op Kind.alloc (.var .z) (.op Kind.free (.var .z)
    (.app .stoup (.pop n (.var (.s .z)))))

def pre : data.spec.Refine ctx .reg := fun _ _ => {Heap.empty}
def post : data.spec.Refine ctx (.lab out) := fun _ _ => {Heap.empty}

def supply (b : Bool) : Set Loc := {l | l.2 = b}

end Silmaril.SSA.PowersetComparison.Bit
