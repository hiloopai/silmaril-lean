module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Admission.Check.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition

open ExactRf.Semantics (Value evalWith)

/-- The actual application and Boolean result sort in the portable DAG. -/
structure App (a : MemoryAssertions.Capture) (root : Nat) (op : String) (args : List Nat) where
  index : Nat
  decl : MemoryAssertions.Declaration
  term_at : a.terms[root]? = some (.app index args)
  decl_at : a.decls[index]? = some decl
  operator : decl.op = op
  result : a.sorts[decl.range]? = some .bool

/-- The particular installed `not` root, not a recreated term with the
same truth value. Its child must be the recorded positive conjunction. -/
structure Layout (a : MemoryAssertions.Capture) (it : Iteration) where
  factors : List Nat
  positive : App a it.blockInput.term "and" factors
  installed : App a it.blocker.term "not" [it.blockInput.term]

def readApp (a : MemoryAssertions.Capture) (root : Nat) (op : String) :
    Option ((args : List Nat) × App a root op args) :=
  match hr : a.terms[root]? with
  | some (.app d args) =>
    match hd : a.decls[d]? with
    | some decl =>
      if h : decl.op = op ∧ a.sorts[decl.range]? = some .bool then
        some ⟨args, ⟨d,decl,hr,hd,h.1,h.2⟩⟩
      else none
    | none => none
  | _ => none

/-- Resolve both actual roots and preserve the conjunction's child order. -/
def layout (a : MemoryAssertions.Capture) (it : Iteration) : Option (Layout a it) := do
  let ⟨factors, positive⟩ ← readApp a it.blockInput.term "and"
  let ⟨args, installed⟩ ← readApp a it.blocker.term "not"
  if h : args = [it.blockInput.term] then some ⟨factors,positive,h ▸ installed⟩ else none

/-- Two application nodes sit above each factor in the installed root.
Unobserved or non-Boolean operands fail; they do not count as false. -/
def factor (a : MemoryAssertions.Capture) (t : Admission.Table) (i : Nat) : Option Bool :=
  (evalWith (Admission.strictAlgebra t) a 54 i).bind Value.asBool

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.Enumerator.BlockTransition
