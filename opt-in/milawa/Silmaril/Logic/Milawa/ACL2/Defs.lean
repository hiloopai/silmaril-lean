module

public import Silmaril.Logic.Milawa.Thms
public import Silmaril.Logic.ACL2.Books.Thms
public import Silmaril.Logic.ACL2.Standard.Objects.Defs

@[expose] public section

namespace Silmaril.Milawa.ACL2Bridge

open CategoryTheory Silmaril.Logic
open ACL2 (Signature Model Presentation)

/-- Calls use resolved names in a dedicated package of the bridge signature. -/
def callName (name : String) : ACL2.Name := ⟨"MILAWA", name⟩

/-- Primitives with special source meanings need a separate interpretation theorem. -/
def allowedCall (name : String) : Bool :=
  functionName name && !["T", "LAMBDA", "IF", "EQUAL", "NOT", "CONS", "CAR", "CDR", "CONSP",
    "RANK", "ORDP", "ORD<", "SYMBOLP", "SYMBOL-<", "NATP", "<", "+", "-"].contains name &&
    (ACL2.Standard.Symbol.ofName? (callName name)).isSome

structure Scope where
  names : List String
  distinct : names.Nodup

inductive Quotation where
  | nil | truth
  | cons (head tail : Quotation)

def Quotation.read : Object → Option Quotation
  | .symbol name =>
    if name = "NIL" then some .nil else if name = "T" then some .truth else none
  | .nat _ => none
  | .cons head tail => return .cons (← read head) (← read tail)

def Quotation.object : Quotation → Object
  | .nil => Object.nil
  | .truth => .symbol "T"
  | .cons head tail => .cons head.object tail.object

def Quotation.denote (P : ACL2.Primitives) : Quotation → P.Value
  | .nil => P.nil
  | .truth => P.truth
  | .cons head tail => P.cons (head.denote P) (tail.denote P)

def Quotation.translate {S : Signature} {n : Nat} : Quotation → ACL2.Term S n
  | .nil => .nil
  | .truth => .truth
  | .cons head tail => .cons head.translate tail.translate

inductive ScopedTerm (S : Signature) (n : Nat) where
  | var (i : Fin n)
  | quote (value : Quotation)
  | call {k : Nat} (name : String) (allowed : allowedCall name = true)
    (arity : S.arity (callName name) = some k) (args : Fin k → ScopedTerm S n)

inductive ScopedFormula (S : Signature) (n : Nat) where
  | equal (lhs rhs : ScopedTerm S n)
  | not (arg : ScopedFormula S n)
  | or (lhs rhs : ScopedFormula S n)

section
variable {S T : Signature} {n : Nat}

def ScopedTerm.map (σ : S ⟶ T) : ScopedTerm S n → ScopedTerm T n
  | .var i => .var i
  | .quote q => .quote q
  | .call name allowed arity args => .call name allowed (σ.preserve arity) (fun i => (args i).map σ)

def ScopedFormula.map (σ : S ⟶ T) : ScopedFormula S n → ScopedFormula T n
  | .equal x y => .equal (x.map σ) (y.map σ)
  | .not p => .not (p.map σ)
  | .or p q => .or (p.map σ) (q.map σ)

def ScopedTerm.denote (M : Model S) (env : Fin n → M.primitives.Value) :
    ScopedTerm S n → M.primitives.Value
  | .var i => env i
  | .quote q => q.denote M.primitives
  | .call name _ arity args => M.interpret ⟨callName name, arity⟩ (fun i => (args i).denote M env)

def ScopedFormula.holds (M : Model S) (env : Fin n → M.primitives.Value) :
    ScopedFormula S n → Prop
  | .equal x y => x.denote M env = y.denote M env
  | .not p => ¬p.holds M env
  | .or p q => p.holds M env ∨ q.holds M env

def ScopedTerm.translate : ScopedTerm S n → ACL2.Term S n
  | .var i => .var i
  | .quote q => q.translate
  | .call name _ arity args => .app ⟨callName name, arity⟩ (fun i => (args i).translate)

def ScopedFormula.translate : ScopedFormula S n → ACL2.Term S n
  | .equal x y => .equal x.translate y.translate
  | .not p => .ite p.translate .nil .truth
  | .or p q => .ite p.translate .truth q.translate

def ScopedFormula.sentence (p : ScopedFormula S n) : ACL2.Sentence S :=
  ⟨n, p.translate⟩

end

mutual
  def checkTerm (S : Signature) (scope : Scope) : Term → Option (ScopedTerm S scope.names.length)
    | .var name =>
      if variableName name then (scope.names.finIdxOf? name).map .var else none
    | .quote value => value |> Quotation.read |>.map .quote
    | .call name args => do
      if ha : allowedCall name = true then
        if hn : S.arity (callName name) = some args.length then
          return .call name ha hn (← checkArgs S scope args)
        else none
      else none

  def checkArgs (S : Signature) (scope : Scope) :
      (args : Arguments) → Option (Fin args.length → ScopedTerm S scope.names.length)
    | .nil => some Fin.elim0
    | .cons head tail =>
      return Fin.cases (← checkTerm S scope head) (← checkArgs S scope tail)
end

def checkFormula (S : Signature) (scope : Scope) :
    Formula → Option (ScopedFormula S scope.names.length)
  | .pequal x y => return .equal (← checkTerm S scope x) (← checkTerm S scope y)
  | .pnot p => return .not (← checkFormula S scope p)
  | .por p q => return .or (← checkFormula S scope p) (← checkFormula S scope q)

/-- Relate the kernel's object semantics to a particular ACL2 model. An injection suffices
for assignments in its image. Full ACL2 satisfaction additionally requires coverage of all
assignments. The call law is required at every permitted declaration of the target signature. -/
structure Correspondence {S : Signature} (M : Model S) (interpret : Interpretation) where
  embed : Object → M.primitives.Value
  injective : Function.Injective embed
  nil : embed Object.nil = M.primitives.nil
  truth : embed (.symbol "T") = M.primitives.truth
  cons : ∀ x y, embed (.cons x y) = M.primitives.cons (embed x) (embed y)
  call : ∀ {k name}, allowedCall name = true →
    (arity : S.arity (callName name) = some k) → ∀ args : Fin k → Object,
      embed (interpret name (List.ofFn args)) =
        M.interpret ⟨callName name, arity⟩ (fun i => embed (args i))

/-- The full Milawa value domain itself is also an instance of the ACL2 core primitives. -/
def objectPrimitives : ACL2.Primitives where
  Value := Object
  nil := Object.nil
  truth := .symbol "T"
  cons := .cons
  car := fun | .cons x _ => x | _ => Object.nil
  cdr := fun | .cons _ y => y | _ => Object.nil
  consp := fun | .cons .. => true | _ => false
  truth_ne_nil := by decide
  consp_nil := rfl
  consp_truth := rfl
  consp_cons _ _ := rfl
  car_cons _ _ := rfl
  cdr_cons _ _ := rfl
  car_atom x h := by cases x <;> first | rfl | contradiction
  cdr_atom x h := by cases x <;> first | rfl | contradiction

def objectModel (S : Signature) (interpret : Interpretation) : Model S :=
  ⟨objectPrimitives, fun f args => interpret f.val.symbol (List.ofFn args)⟩

def objectCorrespondence (S : Signature) (interpret : Interpretation) :
    Correspondence (objectModel S interpret) interpret :=
  ⟨id, fun _ _ h => h, rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

end Silmaril.Milawa.ACL2Bridge
