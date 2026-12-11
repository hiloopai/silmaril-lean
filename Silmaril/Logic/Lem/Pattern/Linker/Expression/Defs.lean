module

public import Silmaril.Logic.Lem.Pattern.Linker.Scope.Defs

/-! # Semantic rules for pattern expressions in the standard linker

The result must have the value of the first matching source row, for every
environment. The premises are exactly the scrutinee and the bodies under
their pattern binders. The rules do not mention a decision-tree compiler.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Linker

open Core Elaboration
open Expression (Rows packed pack)

variable {I : TypeModel} {O : @Observations I} {F : Fragment} {M : @Model I F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}

/-- Source order and specialization at the input type. -/
def Aligned (R : Resolver M ps.length) (rows : Rows) (cs : List (Clause M l a r)) : Prop :=
  rows.length = cs.length ∧ ∀ (i : Nat) c, cs[i]? = some c →
    ∃ src rhs, rows[i]? = some (src, rhs) ∧ R.resolve l src a = .ok ⟨c.pat, c.linear⟩

/-- Alignment rules out truncation. Even unreachable RHSs require premises. -/
def bodies (rows : Rows) (cs : List (Clause M l a r)) : List (Premise F ps) :=
  rows.zipWith (fun row c => child (c.pat.scope l) row.2 c.body) cs

inductive Input (R : Resolver M ps.length) : Surface.ExprNode → Surface.Expr → Rows → Prop where
  | cases (u rows) : Input R (.cases (some u) rows) u rows
  | letIn (b e) : Input R (.letIn b e) (Expression.localBinding R b).2
      [((Expression.localBinding R b).1, e)]

/-- Explicit matches cover the whole domain. A local binding need only
cover the checked initializer in every environment. -/
def InputCoverage (e : Surface.ExprNode) (u : Term F l.ctx a) (cs : List (Clause M l a r)) : Prop :=
  match e with
  | .letIn .. => ∀ δ ρ, ∃ c ∈ cs, ∃ σ, c.pat.Matches δ (u.eval M δ ρ) l ρ σ
  | _ => Covers cs

/-- Only the nil/cons tags down the tail. No observation of a head element. -/
def listSpine : Nat → Cube
  | 0 => [([], false)]
  | k + 1 => ([], true) :: Cube.under [false, true] (listSpine k)

/-- Length of the checked initializer under every type and local assignment. -/
def HasLength (M : Model F) {n d : Nat} {Γ : Ctx n d} {b : Ty n}
    (u : Term F Γ (.list b)) (k : Nat) : Prop :=
  ∀ δ ρ, (show List (Val δ b) from u.eval M δ ρ).length = k

inductive Parameters : Surface.ExprNode → Nat → Rows → Prop where
  | cases (rows) : Parameters (.cases none rows) 1 rows
  | lambda (p qs rhs) : Parameters (.lambda (p :: qs) rhs) (qs.length + 1)
      [(Expression.params p qs, rhs)]

inductive Denotes (R : Resolver M ps.length) (l : Locals ps.length) :
    Surface.ExprNode → {r : Ty ps.length} → Term F l.ctx r → List (Premise F ps) → Prop where
  | input {e src rows a r} (u : Term F l.ctx a) (cs : List (Clause M l a r)) (t : Term F l.ctx r) :
      Input R e src rows → Aligned R rows cs → InputCoverage e u cs →
      (∀ δ ρ, ∃ i, First δ ρ (u.eval M δ ρ) cs i (t.eval M δ ρ)) →
      TupleArity.Consistent rows.arities →
      Denotes R l e t (child l src u :: bodies rows cs)
  | function {e k rows r} (ts : Ctx ps.length (k+1))
      (cs : List (Clause M l (packed ts) r)) (t : Term F l.ctx (Ty.arrows ts r)) :
      Parameters e (k+1) rows → Aligned R rows cs → Covers cs →
      (∀ δ ρ xs, ∃ i, First δ ρ (pack δ ts xs) cs i (Curried.uncurry δ ts r (t.eval M δ ρ) xs)) →
      TupleArity.Consistent rows.arities →
      Denotes R l e t (bodies rows cs)

variable {w : World} {ns : Namespace}

/-- A rule instance over the designated model, with all recursive judgments. -/
structure ResultStep {O : @Observations w.types} (R : @Resolver w.types O _ w.runtime ps.length)
    (ns : Namespace) (l : Locals ps.length) (e : Surface.ExprNode) where
  type : Ty ps.length
  term : Term w.frag l.ctx type
  children : List (Premise w.frag ps)
  denotes : Denotes R l e term children
  checked : ∀ c ∈ children, Justified w ns c

end Silmaril.Logic.Lem.Pattern.Linker
