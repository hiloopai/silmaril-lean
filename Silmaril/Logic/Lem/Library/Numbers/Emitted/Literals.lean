module

public import Silmaril.Logic.Lem.Library.Numbers.Emitted.Reconstruction

/-! # Recover signed inputs from installed scalar methods and literal payloads -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Numbers.Emitted.Source
open Core Elaboration Standard.VerifiedTargets

variable {t ss} (d : Standard.Linked t ss)
abbrev scalarTypes := Scalar.types d.prepared.types

theorem scalarEq : d.development.world.types = scalarTypes d :=
  d.development.files.extension.types_eq.trans d.prepared.scalars.eq_types.symm

/-- Follow the component and the transport used by the actual numeral
hook. This allows checking a payload by conversion without reducing
a runtime across a propositional equality of type models. -/
def literalImports : Library.Adapter.Imports _ d.development.world (scalarEq d) :=
  let p := d.prepared
  let i : Component (Library.Adapter.rules t p.types) p.rules (Scalar.types p.types) :=
    p.scalars.eq_types.symm ▸ p.scalarPart p.expressionPart
  includeThrough (i.includes d.development.files.extension.rules_eq (scalarEq d)) (Library.Adapter.ownBasis t p.types)

abbrev intOf := Scalar.External.fromNumeral .int

structure ScalarMethod (o : Scalar.External) where
  sym : d.development.world.frag.Const o.scheme
  found : d.development.world.lookup o.key = some ⟨o.scheme,sym⟩
  job : Agreement.provided d o.key

def scalarMethod? (o : Scalar.External) : Option (ScalarMethod d o) := do
  let v ← Shallow.value? d.development o.key o.scheme
  if h : v.key = o.key ∧ Agreement.provided d o.key then
    return ⟨v.symbol,(congrArg _ h.1.symm).trans v.found,h.2⟩
  else none

abbrev Expr (a : Ty 0) := Closed d.development.world.frag a

def selectOne {a} (u : Expr d a) : Expr d a :=
  let data := d.development.world.data
  Classes.Dictionary.project data (Classes.Dictionary.pack data (fun _ : Fin 1 => u)) 0

def convert (e : ScalarMethod d intOf) : Expr d (N.arr I) :=
  selectOne d (.lam (.app (Indreln.Binders.global e.sym) (.var 0)))

def negate (e : ScalarMethod d .intNegate) : Expr d (I.arr I) :=
  selectOne d (Indreln.Binders.global e.sym)

def scalarMatch? {a} (u v : Expr d a) :=
  let keep := fun k => k == intOf.key || k == Scalar.External.intNegate.key
  Directives.Linker.compareBodiesWith (s := ⟨0,a⟩) d.development.world.symbolEq
    (unfoldTerm d.development.files.extension keep u) v

structure Methods where
  pos : Expr d (N.arr I)
  neg : Expr d (I.arr I)
  conv : ScalarMethod d intOf
  minus : ScalarMethod d .intNegate
  positive : (scalarMatch? d pos (convert d conv)).isSome
  negative : (scalarMatch? d neg (negate d minus)).isSome

def unary? {a} (b : Ty 0) : Expr d a → Option (Expr d (b.arr a))
  | .app (a := c) f _ => if h : c = b then some (h ▸ f) else none
  | _ => none

def methods? {q} (s : Shape d .negative q) : Option (Methods d) := do
  let p ← unary? d N s.args.rhs
  let n ← unary? d I s.args.lhs
  let f ← scalarMethod? d intOf
  let g ← scalarMethod? d .intNegate
  if h : (scalarMatch? d p (convert d f)).isSome ∧ (scalarMatch? d n (negate d g)).isSome then
    return ⟨p,n,f,g,h.1,h.2⟩
  else none

variable {d} (m : Methods d)

def Methods.literal (k : Nat) : Expr d I := Library.Adapter.applyNumeral (literalImports d) m.pos k

def Methods.input : Claim → Expr d I
  | .negative => .app m.neg (m.literal 11)
  | .reduced => m.literal 8

def Shape.right {c q} (s : Shape d c q) : Expr d Q := Directives.Linker.beta (.letIn s.bind.seed s.expr.rhs)

def Shape.Right {c q} (s : Shape d c q) : Prop :=
  match c with
  | .negative => s.right = Directives.Linker.beta s.bind.seed
  | .reduced => ∃ f : Expr d (I.arr Q),
      s.right = .app f (m.literal 2) ∧ (compare? (d := d) f (use s.L .fromInt)).isSome

end Silmaril.Logic.Lem.Library.Numbers.Emitted.Source
