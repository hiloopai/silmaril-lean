module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.Asserted.Defs

/-! # One asserted-parent `and-elim` edge

Only this rule is accepted. The parent is a checked asserted proof node,
not an assumed derived clause, hypothesis, or theory lemma. -/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim

open Silmaril.Logic.Smt

structure Edge where
  ordinal : Nat
  parent : Nat
  parentConclusion : Nat
  conclusion : Nat
  operand : Nat

def decode (bytes : ByteArray) : Option Edge := do
  guard (bytes.size ≤ 4096 && wireBytes bytes)
  let some [.list [.atom "typed-or-and-elim-v1", .list [.atom "node", n, .atom "and-elim",
    .list [.atom "premises", p], .list [.atom "parent-conclusion", q],
    .list [.atom "conclusion", c], .list [.atom "operand", i]]]] :=
      readForms bytes.data.toList | none
  return ⟨← TypedOr.nat n, ← TypedOr.nat p, ← TypedOr.nat q, ← TypedOr.nat c, ← TypedOr.nat i⟩

def andKey : SE := .list [.atom "op", .atom "and", .list [boolSort, boolSort], boolSort]

def conjunction (xs : List SE) : SE := .list [boolSort, andKey, .list xs]

mutual

/-- Interpret the fully typed conjunction form with its Boolean semantics.
All other complete typed terms are assigned a value by the shared valuation. -/
def eval (v : SE → Bool) : SE → Bool
  | .list [.atom "bool", .list [.atom "op", .atom "and", .list [.atom "bool", .atom "bool"], .atom "bool"],
      .list xs] => evalAll v xs
  | t => v t

def evalAll (v : SE → Bool) : List SE → Bool
  | [] => true
  | x :: xs => eval v x && evalAll v xs

end

structure Linked (p : LinkedPacket) (a : Asserted.Projection) (e : Edge) where
  leaf : Asserted.Leaf
  member : leaf ∈ a.leaves
  operands : List SE
  child : SE
  parentTerm : Asserted.boolTerm p leaf.conclusion = some (conjunction operands)
  childTerm : Asserted.boolTerm p e.conclusion = some child
  atOperand : operands[e.operand]? = some child

def link (p : LinkedPacket) (a : Asserted.Projection) (e : Edge) : Option (Linked p a e) := do
  guard (0 < e.ordinal && e.ordinal < a.proofNodes &&
    !(a.leaves.any (fun l => l.ordinal == e.ordinal)))
  let l ← a.leaves.attach.find? (fun l => l.val.ordinal == e.parent)
  guard (l.val.conclusion == e.parentConclusion)
  let n ← p.nodes[e.parentConclusion]?
  guard (n.kids[e.operand]? == some e.conclusion)
  let .list [_, _, .list operands] := n.expanded | none
  let child ← Asserted.boolTerm p e.conclusion
  if h : Asserted.boolTerm p l.val.conclusion = some (conjunction operands) ∧
      Asserted.boolTerm p e.conclusion = some child ∧ operands[e.operand]? = some child then
    some ⟨l.val, l.property, operands, child, h.1, h.2.1, h.2.2⟩
  else none

def validate (packet asserted derived : ByteArray) : Bool :=
  match decodeLinked true packet, Asserted.decode asserted, decode derived with
  | some p, some a, some e => Asserted.check p a && (link p a e).isSome
  | _, _, _ => false

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.TypedOr.AndElim
