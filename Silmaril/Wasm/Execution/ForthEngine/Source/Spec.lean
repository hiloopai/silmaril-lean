module

public import Silmaril.Wasm.Execution.ForthEngine.Source.Defs

/-! # Structured continuations and their positions in resident code -/

@[expose] public section
namespace Silmaril.Wasm.Execution.ForthEngine.Source

/-- A source continuation contains syntax, never a program counter.
Loop continuations retain the loop, not a chain of earlier iterations. -/
inductive Cont
  | ret
  | act (a : Action) (k : Cont)
  | call (id : Nat) (k : Cont)
  | choose (yes no : Cont)
  | join (k : Cont)
  | back (loop : Block) (k : Cont)
  | test (loop : Block) (k : Cont)
  deriving Repr, DecidableEq

/-- Expose the next action without traversing calls or unfolding back edges.
Finishing the true arm of IF costs one join. EXIT discards the local continuation. -/
def Block.start : Block → Cont → Cont
  | .empty, k => k
  | .act a, k => .act a k
  | .call n, k => .call n k
  | .exit, _ => .ret
  | .seq a b, k => a.start (b.start k)
  | .branch a b, k => .choose (a.start (.join k)) (b.start k)
  | .until a, k => a.start (.test (.until a) k)
  | .again a, k => a.start (.back (.again a) k)
  | .whileDo a b, k => a.start (.choose (b.start (.back (.whileDo a b) k)) k)

inductive Next
  | ret
  | act (a : Action) (k : Cont)
  | call (id : Nat) (k : Cont)
  | choose (yes no : Cont)
  | jump (k : Cont)

def Cont.view : Cont → Next
  | .ret => .ret
  | .act a k => .act a k
  | .call n k => .call n k
  | .choose y n => .choose y n
  | .join k => .jump k
  | .back b k => .jump (b.start k)
  | .test b k => .choose k (b.start k)

/-- Every instruction of a fragment occurs at its expected offset. -/
def Span (r : Resident) (i : Nat) (ws : List InstrPair) : Prop :=
  ∀ j w, ws[j]? = some w → r.code[i+j]? = some w

/-- Relate a source continuation to an absolute instruction index. Back
edges use a finite fragment witness instead of recursively unfolding loops. -/
inductive Located (r : Resident) : Cont → Nat → Prop
  | ret {i} : r.code[i]? = some returnOp → Located r .ret i
  | act {a k i} : r.code[i]? = some a.pair → Located r k (i+1) → Located r (.act a k) i
  | call {n k i} : r.code[i]? = some (transfer .call (position r.directory n)) →
      n < r.directory.size → Located r k (i+1) → Located r (.call n k) i
  | choose {y n i j} : r.code[i]? = some (transfer .jz j) →
      Located r y (i+1) → Located r n j → Located r (.choose y n) i
  | join {k i j} : r.code[i]? = some (transfer .jump j) → Located r k j → Located r (.join k) i
  | back {b k i j} : r.code[i]? = some (transfer .jump j) →
      Span r j (b.emit r.directory j) → b.check r.directory.size = .ok () →
      Located r k (j+b.width) → Located r (.back b k) i
  | test {b k i j} : r.code[i]? = some (transfer .jz j) →
      Span r j (b.emit r.directory j) → b.check r.directory.size = .ok () →
      Located r k (j+b.width) → Located r k (i+1) → Located r (.test b k) i

/-- All prospective control successors of the actual fetched instruction. -/
inductive Fetch (r : Resident) : Next → Nat → Prop
  | ret {i} : r.code[i]? = some returnOp → Fetch r .ret i
  | act {a k i} : r.code[i]? = some a.pair → Located r k (i+1) → Fetch r (.act a k) i
  | call {n k i} : r.code[i]? = some (transfer .call (position r.directory n)) →
      n < r.directory.size → Located r k (i+1) → Fetch r (.call n k) i
  | choose {y n i j} : r.code[i]? = some (transfer .jz j) →
      Located r y (i+1) → Located r n j → Fetch r (.choose y n) i
  | jump {k i j} : r.code[i]? = some (transfer .jump j) → Located r k j → Fetch r (.jump k) i

/-- Relate the entire dictionary, including shadowed definitions. -/
inductive Installed (r : Resident) : List (String × Block) → List (String × Nat) → Prop
  | nil : Installed r [] []
  | cons {name b i bs ds} : Located r (b.start .ret) i →
      Installed r bs ds → Installed r ((name, b) :: bs) ((name, i) :: ds)

/-- Certificate for a complete assembly. -/
structure Layout (p : Program) (r : Resident) : Prop where
  size : r.code.length = p.size
  fits : r.code.length ≤ maxSlots.toNat
  main : Located r (p.main.start .ret) 0
  definitions : Installed r p.blocks r.directory.toList

/-- Both the original instructions and the ordered directory survive. -/
structure Extends (old new : Resident) : Prop where
  code : old.code <+: new.code
  directory : old.directory.toList <+: new.directory.toList

/-- Evidence from incremental assembly. The new top level can run on
the combined dictionary, and all previous continuations remain valid. -/
structure Appended (p q : Program) (old : Resident) (x : Extension) (limit : Nat) : Prop where
  layout : Layout (p.join q) x.resident
  extends_ : Extends old x.resident
  delta : x.resident.code = old.code ++ x.delta
  length : x.resident.code.length ≤ limit
  address : x.entry.toNat = old.code.length
  entry : Located x.resident (q.main.start .ret) x.entry.toNat

end Silmaril.Wasm.Execution.ForthEngine.Source
