module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine.Heads

/-! # Whole comparator and closed operand checks -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
open Core Elaboration CrossTarget Observations
open Numbers.Emitted (Operands operands?)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
  (c : Linked.Certificate d) {a : Ty 0}

abbrev Source := Closed (world d).frag
abbrev Prover := Closed (F d)
def keep := Word.symbols.map (·.key)

theorem boolTable (f : Bool → Bool → Bool) (i : DecidableEq (val d .bool))
    (h : f false false = true ∧ f false true = false ∧ f true false = false ∧ f true true = true) :
    f = ((Rel.eq .bool i).template d c).closed := by
  rw [Subsingleton.elim i (inferInstanceAs (DecidableEq Bool))]
  funext x y
  cases x <;> cases y <;> simp only [h.1, h.2.1, h.2.2.1, h.2.2.2] <;> rfl

/-- The Boolean Eq instance is an equivalence operation. Check the
whole relation, including both off-diagonal cases. -/
def truthTable? (rd : Reader d) (u : Source d (Basic.cmpTy .bool)) (i : DecidableEq (val d .bool)) :
    Option (PLift (eval d u = ((Rel.eq .bool i).template d c).closed)) := do
  let v := compute d rd u
  let f : Bool → Bool → Bool := v.val
  if h : f false false = true ∧ f false true = false ∧ f true false = false ∧ f true true = true then
    return ⟨v.property.symm.trans (boolTable d c f i h)⟩
  else none

def boolean? (rd : Reader d) : {a : Ty 0} → (u : Source d (Basic.cmpTy a)) → (p : Rel d a) →
    Option (PLift (eval d u = (p.template d c).closed))
  | .bool, u, .eq _ i => truthTable? d c rd u i
  | _, _, _ => none

def method? (rd : Reader d) (u : Source d (Basic.cmpTy a)) (p : Rel d a) :
    Option (PLift (eval d u = (p.template d c).closed)) := do
  let v := p.template d c
  if let some ⟨e⟩ := Reduction.same u v.term then
    return ⟨(congrArg (eval d) e).trans (v.law _)⟩
  if let some z := Assertions.comparator? d c keep u then
    let ⟨e⟩ ← Reduction.same z.val v.term
    return ⟨z.property.symm.trans ((congrArg (eval d) e).trans (v.law _))⟩
  boolean? d c rd u p

structure OperandsMatch (q : Source d .bool) (p : Prover d .bool) where
  arg : Ty 0
  source : Operands arg q
  printed : Operands arg p
  rel : Rel d arg
  head : printed.op = embed d (.rel rel)
  op : eval d source.op = (rel.template d c).closed
  left : eval d source.lhs = value d c printed.lhs
  right : eval d source.rhs = value d c printed.rhs

def checkValue (rd : Reader d) (u : Source d a) (v : Prover d a) : Option (PLift (eval d u = value d c v)) := do
  let x := compute d rd u
  let i ← dec? d c.shapes a
  letI := i
  if h : x.val = value d c v then return ⟨x.property.symm.trans h⟩ else none

def pair? (rd : Reader d) (q : Source d .bool) (p : Prover d .bool) : Option (OperandsMatch d c q p) := do
  let .app (a := a) .. := p | none
  let s ← operands? a q
  let v ← operands? a p
  let ⟨rel, head⟩ ← relation? d v.op
  let ⟨op⟩ ← method? d c rd s.op rel
  let ⟨x⟩ ← checkValue d c rd s.lhs v.lhs
  let ⟨y⟩ ← checkValue d c rd s.rhs v.rhs
  return ⟨a, s, v, rel, head, op, x, y⟩

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Machine
