module

public import Silmaril.Logic.Lem.Pattern.Source.Rows
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Thms
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Recovering row bodies from the ordered decision term -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression
variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {n d : Nat} {Γ : Ctx n d} {a r : Ty n}

def gather {n : Nat} {β : Fin n → Type} (f : ∀ i, Option (β i)) : Option (∀ i, β i) :=
  (Read.children? (fun i => (f i).map ULift.up)).map fun xs i => (xs i).down

namespace Matrix

/-- Candidate arms only. The caller checks the test, operation and
unreachable branches by comparing the complete emitted decision. -/
def branches? (t : Term F Γ r) : Option (Term F Γ r × Term F Γ r) := do
  let no ← Read.argument? r t
  let yes ← Read.argument? r no.fn
  return (yes.arg, no.arg)

/-- When the first row is a binder, its successful branch applies the
abstracted body to the complete input. Recover only that operand.
It is still a child in the outer scope and the entire matrix must agree. -/
def boundInput? (R : Resolver M n) (pat : Surface.Pattern) {l : Locals n} (t : Term F l.ctx r) :
    Option (Pattern.Expression.Typed F l) := do
  let (yes, _) ← branches? t
  let .app (a := a) (.lam _) u := yes | none
  let .ok ⟨.bind _, _⟩ := R.resolve l pat a | none
  return ⟨a,u⟩

/-- Undo selector applications in reverse binder order. -/
def head? {a r : Ty n} (p : Pat M a) (v : Term F Γ r) : Option (Term F Γ (p.arrows r)) :=
  match p with
  | .wild => some v
  | .bind _ => (Read.argument? a v).map (·.fn)
  | .via _ p => head? p v
  | .both p q => head? q v >>= head? p

/-- Open the lambdas in introduction order, keeping the exact row scope. -/
def body? {a r : Ty n} (p : Pat M a) (l : Locals n) (t : Term F l.ctx (p.arrows r)) :
    Option (Term F (p.scope l).ctx r) :=
  match p with
  | .wild => some t
  | .bind _ => match t with
    | .lam b => some b
    | _ => none
  | .via _ p => body? p l t
  | .both p q => body? p l t >>= body? q (p.scope l)

/-- Walk the spine once in source order. The final fallback is not a row. -/
def outcomes? (k : Nat) (t : Term F Γ r) (acc : Array (Term F Γ r) := #[]) :
    Option (Array (Term F Γ r)) :=
  match k with
  | 0 => some acc
  | k+1 => do
    let (yes, no) ← branches? t
    outcomes? k no (acc.push yes)

end Matrix

namespace Arms
variable {ps : List String} {l : Locals ps.length} {a r : Ty ps.length} {rows : Pattern.Expression.Rows}
  {R : Resolver M ps.length} (A : Arms R l a rows)

/-- Each candidate goes to its original child site. No permission or
lowering evidence is inferred from finding these operands. -/
def recovered? {k : Nat} {Δ : Ctx ps.length k} (t : Term F Δ r)
    (undo : {b : Ty ps.length} → Term F Δ b → Option (Term F l.ctx b)) :
    Option (∀ i, (A.sites r i).Code F) := do
  let vs ← Matrix.outcomes? rows.length t
  let one (i : Fin rows.length) : Option ((A.sites r i).Code F) := do
    let yes ← vs[i.val]?
    let fn ← Matrix.head? (A.pat i) yes
    let body ← Matrix.body? (r := r) (A.pat i) l (← undo fn)
    return (scope _).property.outward body
  gather one

/-- The currier introduces a temporary packed parameter. Remove it
only when the closed row really is a weakening, even under lambdas. -/
def fromFunction? {b : Ty ps.length} (t : Term F l.ctx b) (r : Ty ps.length) :
    Option (∀ i, (A.sites r i).Code F) := do
  let app ← Read.argument? (.arr a r) t
  let .lam v := app.arg | none
  A.recovered? v (fun f => (Recursion.Ranked.narrow (Directives.Inline.shift l.ctx a) f).map Subtype.val)

end Arms
end Silmaril.Logic.Lem.Pattern.Source
