module

public import Silmaril.Logic.Milawa.Defs
public import Std.Data.DHashMap.Basic

@[expose] public section

namespace Silmaril.Milawa.Level2

inductive FactKind where
  | axiom
  | theorem
  deriving DecidableEq, Hashable

def FactKind.method : FactKind → Method
  | .axiom => .axiom
  | .theorem => .theorem

structure FactKey where
  kind : FactKind
  formula : Formula
  deriving DecidableEq

-- Hashes select candidates. The cache uses the derived exact structural equality.
mutual
  private def termHash : Nat → Term → UInt64
    | 0, _ => 0
    | _ + 1, .var name => mixHash 1 (hash name)
    | _ + 1, .quote (.symbol name) => mixHash 2 (hash name)
    | _ + 1, .quote (.nat n) => mixHash 3 (hash n)
    | _ + 1, .quote (.cons ..) => 4
    | d + 1, .call name args => mixHash (hash name) (argsHash d args)
    | d + 1, .lambdaApp names _ args => mixHash (hash names) (argsHash d args)

  private def argsHash : Nat → Arguments → UInt64
    | 0, _ | _ + 1, .nil => 0
    | d + 1, .cons a as => mixHash (termHash d a) (argsHash d as)
end

private def formulaHash : Nat → Formula → UInt64
  | 0, _ => 0
  | d + 1, .pnot p => mixHash 1 (formulaHash d p)
  | d + 1, .por p q => mixHash (formulaHash d p) (formulaHash d q)
  | d + 1, .pequal l r => mixHash (termHash d l) (termHash d r)

@[no_expose] instance : Hashable FactKey :=
  ⟨fun key => mixHash (hash key.kind) (formulaHash 8 key.formula)⟩

def FactKey.check (ctx : Context) (arity : String → Nat → Bool) (key : FactKey) : Bool :=
  checkStepWithArity ctx arity key.kind.method key.formula [] none

/-- Entries contain a receipt for the original leaf check in this graph's
context and arity table. Neither a changed formula nor a changed kind is a hit. -/
abbrev CheckedFacts (ctx : Context) (arity : String → Nat → Bool) :=
  Std.DHashMap FactKey (fun key => PLift (key.check ctx arity = true))

def CheckedFacts.ensure {ctx : Context} {arity : String → Nat → Bool}
    (facts : CheckedFacts ctx arity) (key : FactKey) : Option (CheckedFacts ctx arity) :=
  match facts.get? key with
  | some _ => some facts
  | none => if passed : key.check ctx arity = true then
      some (facts.insert key ⟨passed⟩)
    else none

end Silmaril.Milawa.Level2
