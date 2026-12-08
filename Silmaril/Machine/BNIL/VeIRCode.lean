module

public import Silmaril.Machine.BNIL.VeIRPlan

@[expose] public section

namespace Silmaril.Machine.BNIL.VeIR.Plan

open VeIRCore

def arenaRef : Ref := ⟨"%arena", .ptr⟩

/-- The index is local to the block. The label keeps the printed SSA
    definitions in different blocks disjoint. -/
def tmp (label : String) (n : Nat) : String := "%v" ++ label ++ "_" ++ n.repr

def allocCode (size : Nat) : List Instruction :=
  [.bind "%arenaSize" (.const w64 size.toUInt64),
   .bind arenaRef.name (.alloca .arena .i64 ⟨"%arenaSize", .int w64⟩)]

def storeCode (label : String) (n : Nat) (addr value : Ref) : List Instruction :=
  [.bind (tmp label n) (.gepDyn .i64 arenaRef addr),
   .store .i64 value ⟨tmp label n, .ptr⟩]

structure Code where
  body : List Instruction
  next : Nat
  ref : Ref

def bindCode (label : String) (n : Nat) (body : List Instruction) (op : Op) : Code :=
  ⟨body ++ [.bind (tmp label n) op], n + 1, ⟨tmp label n, op.resultType⟩⟩

/-- Emit a straight-line fragment that evaluates the template, leaves its
    result in an SSA register and returns the next free register index. -/
def Scalar.compile {w : Width} (e : Scalar w) (label : String) (n : Nat) : Code :=
  match e with
  | .lit w x => bindCode label n [] (.const w x)
  | .bin (w := width) op a b =>
    let x := a.compile label n
    let y := b.compile label x.next
    bindCode label y.next (x.body ++ y.body) (.binop op width x.ref y.ref)
  | .cmp (w := width) pred a b =>
    let x := a.compile label n
    let y := b.compile label x.next
    bindCode label y.next (x.body ++ y.body) (.icmp pred width x.ref y.ref)
  | .mux (w := width) c a b =>
    let t := c.compile label n
    let x := a.compile label t.next
    let y := b.compile label x.next
    bindCode label y.next (t.body ++ x.body ++ y.body) (.select t.ref x.ref y.ref width)
  | .resize (src := src) dst signed arg =>
    let x := arg.compile label n
    if src.bits = dst.bits then x
    else
      let op := if dst.bits < src.bits then .trunc src dst x.ref else
        if signed then .sext src dst x.ref else .zext src dst x.ref
      bindCode label x.next x.body op
  | .read addr =>
    let x := addr.compile label n
    let ptr := bindCode label x.next x.body (.gepDyn .i64 arenaRef x.ref)
    bindCode label ptr.next ptr.body (.load .i64 ptr.ref)

end Silmaril.Machine.BNIL.VeIR.Plan
