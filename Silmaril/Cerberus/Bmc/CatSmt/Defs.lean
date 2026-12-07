module

public import Silmaril.Cerberus.Bmc.Cat.Program.Defs
public import Silmaril.Logic.Smt.FiniteGuarded.Defs

/-! Compile the finite CAT AST relative to caller-supplied SMT terms for the
raw fields of `Cat.Env`. This does not construct C execution witnesses. -/

@[expose] public section
namespace Silmaril.Cerberus.Bmc.CatSmt

open Cat Silmaril.Logic.Smt
open FiniteGuarded (TermMatrix baseTerms warshallTerms)

structure Inputs (n : Nat) where
  active : Fin n → Term
  set : BaseSet → Fin n → Term
  rel : BaseRel → TermMatrix n

def neg (t : Term) : Term := .app .not (.cons t .nil)

def anyTerms (ts : List Term) : Term := ts.foldr FiniteGuarded.or (.bool false)
def allTerms (ts : List Term) : Term := ts.foldr FiniteGuarded.and (.bool true)

open FiniteGuarded (and or) in
def Inputs.baseSet {n : Nat} (ι : Inputs n) (s : BaseSet) (a : Fin n) : Term :=
  match s with
  | .u => .bool true
  | .m => or (ι.set .r a) (ι.set .w a)
  | s => ι.set s a

def diag {n : Nat} (a b : Fin n) : Term := .bool (decide (a = b))

open FiniteGuarded (and) in
def Inputs.baseRel {n : Nat} (ι : Inputs n) (r : BaseRel) : TermMatrix n :=
  match r with
  | .id => diag
  | .rfInv => fun a b => ι.rel .rf b a
  | .atomicloc => fun a b => and (diag a b) (ι.rel .atomicloc a a)
  | .nonatomicloc => fun a b => and (diag a b) (ι.rel .nonatomicloc a a)
  | r => ι.rel r

open FiniteGuarded (and or) in
def setTerm {n : Nat} (ι : Inputs n) (a : Fin n) : SetExpr → Term
  | .base s => ι.baseSet s a
  | .union l r => or (setTerm ι a l) (setTerm ι a r)
  | .inter l r => and (setTerm ι a l) (setTerm ι a r)
  | .diff l r => and (setTerm ι a l) (neg (setTerm ι a r))
  | .compl s => neg (setTerm ι a s)

open FiniteGuarded (and or) in
def simpleTerms {n : Nat} {α : Type} (ι : Inputs n) (ref : α → TermMatrix n) :
    SimpleExpr α → TermMatrix n
  | .prim p => ι.baseRel p
  | .ref x => ref x
  | .inv e => fun a b => simpleTerms ι ref e b a
  | .union l r => fun a b => or (simpleTerms ι ref l a b) (simpleTerms ι ref r a b)
  | .inter l r => fun a b => and (simpleTerms ι ref l a b) (simpleTerms ι ref r a b)
  | .seq l r => fun a b => anyTerms ((vertices n).map fun k =>
      and (and (ι.active k) (simpleTerms ι ref l a k)) (simpleTerms ι ref r k b))
  | .diff l r => fun a b => and (simpleTerms ι ref l a b) (neg (simpleTerms ι ref r a b))
  | .identity s => fun a b => and (diag a b) (setTerm ι a s)
  | .prod l r => fun a b => and (setTerm ι a l) (setTerm ι b r)
  | .optional e => fun a b => or (simpleTerms ι ref e a b) (diag a b)

open FiniteGuarded (and or) in
def exprTerms {n : Nat} {α : Type} (ι : Inputs n) (ref : α → TermMatrix n) :
    Expr α → TermMatrix n
  | .simple e => baseTerms ι.active (simpleTerms ι ref e)
  | .plus e => warshallTerms (baseTerms ι.active (simpleTerms ι ref e))
  | .star e => fun a b => or (and (ι.active a) (diag a b))
      (warshallTerms (baseTerms ι.active (simpleTerms ι ref e)) a b)

open FiniteGuarded (and) in
def bindingTerms {n : Nat} {α : Type} (ι : Inputs n) (ref : α → TermMatrix n)
    (e : Expr α) : TermMatrix n :=
  let ((hd, tl), body) := e.prepare
  fun a b => and (and (setTerm ι a hd) (setTerm ι b tl)) (exprTerms ι ref body a b)

def checkTerm {n : Nat} (k : CheckKind) (r : TermMatrix n) : Term :=
  match k with
  | .empty => allTerms ((vertices n).map fun a => allTerms ((vertices n).map fun b => neg (r a b)))
  | .irreflexive => allTerms ((vertices n).map fun a => neg (r a a))
  | .acyclic => allTerms ((vertices n).map fun a => neg (warshallTerms r a a))

def compileChecks {n : Nat} (p : Program) (ι : Inputs n) : Except Error (List Term) :=
  p.checkWith (bindingTerms ι id) (fun k body => checkTerm k (baseTerms ι.active (simpleTerms ι id body)))

/-- Resolve a named binding for observation, without asserting any of its cells. -/
def compileNamed {n : Nat} (p : Program) (ι : Inputs n) (name : Name) : Except Error (TermMatrix n) := do
  let bs ← p.bindWith (bindingTerms ι id)
  bs.require name

/-- Add only ordinary CAT assertions. Declarations and the interpretation of
primitive terms are supplied by the caller. -/
def script (Γ : List (String × Ty)) (checks : List Term) : Script :=
  ⟨Γ.map (fun (x, ty) => .declare x ty) ++ checks.map Cmd.assert ++ [.checkSat]⟩

def compileScript {n : Nat} (p : Program) (ι : Inputs n) (Γ : List (String × Ty)) :
    Except Error Script := (compileChecks p ι).map (script Γ)

/-- Pointwise interpretation, without a naming, uniqueness, or visibility assumption. -/
structure Interprets {n : Nat} (Γ : List (String × Ty)) (ρ : Model)
    (ι : Inputs n) (η : Env n) : Prop where
  active : ∀ a, (ι.active a).eval Γ ρ = some (.bool (η.active a))
  set : ∀ s a, (ι.set s a).eval Γ ρ = some (.bool (η.set s a))
  rel : ∀ r a b, (ι.rel r a b).eval Γ ρ = some (.bool (η.rel r a b))

end Silmaril.Cerberus.Bmc.CatSmt
