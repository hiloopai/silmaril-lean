module

public import Init.Data.BitVec

/-!
# Equality certificates for a single pure SSA output

The caller owns the vocabulary and premises. Slots denote values or mathematical
functions at one width. There is no constructor for an effectful instruction.
See `docs/ssa/pure-equality.md` for the wire format and trust boundary.
-/

@[expose] public section

namespace Silmaril.SSA.PureEq

/-- Ordered bindings. Every argument, input and result has type `BitVec width`. -/
structure Signature where
  width : Nat
  inputs : List String
  unary : List String
  binary : List String
  deriving DecidableEq

/-- Builtins and uninterpreted symbols have disjoint identities. -/
inductive Binary (s : Signature) where
  | add
  | xor
  | symbol (slot : Fin s.binary.length)
  deriving DecidableEq

/-- A typed pure expression obtained by following SSA definition edges. -/
inductive Term (s : Signature) where
  | input (slot : Fin s.inputs.length)
  | zero
  | unary (slot : Fin s.unary.length) (arg : Term s)
  | binary (op : Binary s) (left right : Term s)
  deriving DecidableEq

/-- An interpretation of exactly the declared inputs and pure symbols. -/
structure Model (s : Signature) where
  input : Fin s.inputs.length → BitVec s.width
  unary : Fin s.unary.length → BitVec s.width → BitVec s.width
  binary : Fin s.binary.length → BitVec s.width → BitVec s.width → BitVec s.width

variable {s : Signature}

def Binary.eval (m : Model s) : Binary s → BitVec s.width → BitVec s.width → BitVec s.width
  | .add => (· + ·)
  | .xor => (· ^^^ ·)
  | .symbol i => m.binary i

/-- Pointwise value semantics, including modular addition. -/
def Term.eval (m : Model s) : Term s → BitVec s.width
  | .input i => m.input i
  | .zero => 0
  | .unary i a => m.unary i (a.eval m)
  | .binary op a b => op.eval m (a.eval m) (b.eval m)

structure Equation (s : Signature) where
  lhs : Term s
  rhs : Term s
  deriving DecidableEq

def Equation.Holds (m : Model s) (e : Equation s) : Prop :=
  e.lhs.eval m = e.rhs.eval m

/-- Each entry is an explicit obligation at the *same* interpretation. -/
def Satisfies (m : Model s) (ps : List (Equation s)) : Prop :=
  ∀ e ∈ ps, e.Holds m

/-- The complete proof language. No rule consults a theorem name from a file. -/
inductive Derives (ps : List (Equation s)) : Term s → Term s → Prop where
  | premise (e : Equation s) : e ∈ ps → Derives ps e.lhs e.rhs
  | refl (a) : Derives ps a a
  | symm {a b} : Derives ps a b → Derives ps b a
  | trans {a b c} : Derives ps a b → Derives ps b c → Derives ps a c
  | unary (i) {a b} : Derives ps a b → Derives ps (.unary i a) (.unary i b)
  | binary (op) {a b c d} : Derives ps a b → Derives ps c d →
      Derives ps (.binary op a c) (.binary op b d)
  | xorSelf (a) : Derives ps (.binary .xor a a) .zero
  | addZero (a) : Derives ps (.binary .add a .zero) a

/-- Wire nodes. Arguments are zero-based references to earlier nodes. -/
inductive Node where
  | input (slot : Nat)
  | zero
  | unary (slot arg : Nat)
  | binary (slot left right : Nat)
  | add (left right : Nat)
  | xor (left right : Nat)
  deriving DecidableEq

/-- Child proof references are in operand order. `x` binds the law's sole metavariable. -/
inductive Reason where
  | refl
  | premise (id : Nat)
  | law (rule lemma : String) (x : Nat)
  | cong (children : List Nat)
  | trans (first second : Nat)

structure Step where
  lhs : Nat
  rhs : Nat
  reverse : Bool
  reason : Reason

/-- An index into this table is the premise ID. Both nodes must match the caller. -/
structure Claim where
  lhs : Nat
  rhs : Nat

/-- The last step must prove exactly the indicated pair of SSA outputs. -/
structure Certificate where
  signature : Signature
  nodes : List Node
  premises : List Claim
  lhs : Nat
  rhs : Nat
  steps : List Step

def bindSlot (n i : Nat) : Option (Fin n) :=
  if h : i < n then some ⟨i, h⟩ else none

/-- Resolve each use against the already elaborated prefix. -/
def Node.resolve (ts : List (Term s)) : Node → Option (Term s)
  | .input i => do return .input (← bindSlot _ i)
  | .zero => some .zero
  | .unary i a => do return .unary (← bindSlot _ i) (← ts[a]?)
  | .binary i a b => do return .binary (.symbol (← bindSlot _ i)) (← ts[a]?) (← ts[b]?)
  | .add a b => do return .binary .add (← ts[a]?) (← ts[b]?)
  | .xor a b => do return .binary .xor (← ts[a]?) (← ts[b]?)

def weight : Term s → Nat
  | .input _ | .zero => 1
  | .unary _ a => 1 + weight a
  | .binary _ a b => 1 + weight a + weight b

/-- Reject ambiguous bindings, duplicate nodes and excessive *expanded* term size. -/
def elaborate (s : Signature) (nodes : List Node) : Option (List (Term s)) := do
  let names := s.inputs ++ s.unary ++ s.binary
  guard (0 < s.width && s.width ≤ 64 && names.length ≤ 32 && names.Nodup)
  guard (names.all fun n => !n.isEmpty && n.utf8ByteSize ≤ 32)
  guard (nodes.length ≤ 64 && nodes.Nodup)
  nodes.foldlM (fun ts node => do
    let t ← node.resolve ts
    guard (weight t ≤ 128)
    return ts ++ [t]) []

/-- A proof table entry carries evidence under the caller's unchanged premise list. -/
structure Evidence (ps : List (Equation s)) where
  lhs : Term s
  rhs : Term s
  proof : Derives ps lhs rhs

variable {ps : List (Equation s)}

def Evidence.flip (p : Evidence ps) : Evidence ps :=
  ⟨p.rhs, p.lhs, .symm p.proof⟩

def Evidence.link (p : Evidence ps) (a b : Term s) :
    Option (PLift (Derives ps a b)) :=
  if h : p.lhs = a ∧ p.rhs = b then some ⟨h.1 ▸ h.2 ▸ p.proof⟩ else none

/-- Reconstruct a forward inference from checked children or a fixed law instance. -/
def Reason.infer (ts : List (Term s)) (prior : List (Evidence ps)) (a : Term s) :
    Reason → Option (Evidence ps)
  | .refl => some ⟨a, a, .refl a⟩
  | .premise i =>
    if h : i < ps.length then
      some ⟨_, _, .premise ps[i] (List.getElem_mem h)⟩
    else none
  | .law rule lemma x => do
    let t ← ts[x]?
    if rule == "xor-self" && lemma == "BitVec.xor_self" then
      return ⟨_, _, .xorSelf t⟩
    if rule == "add-zero" && lemma == "BitVec.add_zero" then
      return ⟨_, _, .addZero t⟩
    none
  | .trans i j => do
    let p ← prior[i]?
    let q ← prior[j]?
    if h : p.rhs = q.lhs then
      return ⟨p.lhs, q.rhs, .trans p.proof (h.symm ▸ q.proof)⟩
    else none
  | .cong children => match a, children with
    | .unary i _, [j] => do
      let p ← prior[j]?
      return ⟨_, _, .unary i p.proof⟩
    | .binary op _ _, [j, k] => do
      let p ← prior[j]?
      let q ← prior[k]?
      return ⟨_, _, .binary op p.proof q.proof⟩
    | _, _ => none

/-- Check both endpoints, including the operation and unchanged child contexts. -/
def Step.replay (ts : List (Term s)) (prior : List (Evidence ps)) (step : Step) :
    Option (Evidence ps) := do
  let a ← ts[step.lhs]?
  let b ← ts[step.rhs]?
  let p ← step.reason.infer ts prior (if step.reverse then b else a)
  let oriented := if step.reverse then p.flip else p
  let h ← oriented.link a b
  return ⟨a, b, h.down⟩

/-- Replay every entry. Failure supplies no evidence and leaves the goal open. -/
def replay (ps : List (Equation s)) (goal : Equation s) (c : Certificate) :
    Option (PLift (Derives ps goal.lhs goal.rhs)) := do
  guard (c.signature = s && c.steps.length ≤ 128)
  let root ← c.steps.getLast?
  guard (root.lhs == c.lhs && root.rhs == c.rhs)
  let ts ← elaborate s c.nodes
  guard (c.premises.length ≤ 32)
  let claims ← c.premises.mapM fun claim => do
    return Equation.mk (← ts[claim.lhs]?) (← ts[claim.rhs]?)
  guard (claims = ps)
  let prior ← c.steps.foldlM (fun acc step => do
    let p ← step.replay ts acc
    return acc ++ [p]) ([] : List (Evidence ps))
  let p ← prior.getLast?
  p.link goal.lhs goal.rhs

/-- Boolean interface for kernel reduction on a concrete certificate. -/
def check (ps : List (Equation s)) (goal : Equation s) (c : Certificate) : Bool :=
  (replay ps goal c).isSome

end Silmaril.SSA.PureEq
