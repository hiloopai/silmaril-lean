module

public import Silmaril.Logic.Lem.Pattern.Resolver.Thms
public import Silmaril.Logic.Lem.Pattern.TupleArity.Thms
public import Silmaril.Logic.Lem.Directives.Inline.Defs
public import Silmaril.Logic.Lem.Elaboration.Expression.Defs

/-! # Covered source arms and capture-avoiding abstraction over inputs -/

@[expose] public section

namespace Silmaril.Logic.Lem.Pattern.Expression

open Core Indreln.Binders

variable {I : TypeModel} {O : @Observations I} {n d k : Nat} {F : Fragment} {M : Model F}
  {Γ : Ctx n d} {l : Locals n} {a r : Ty n}

abbrev Rows := List (Surface.Pattern × Surface.Expr)

def Rows.arities (rows : Rows) : TupleArity.Groups :=
  rows.flatMap fun row => TupleArity.ofPattern row.1

/-- Retain the source grouping, exact arm correspondence and coverage. -/
structure RowMatrix (R : Resolver M n) (l : Locals n) (a r : Ty n)
    (body : Surface.Pattern → Resolver.Body F r) (rows : Rows) where
  clauses : List (Clause M l a r)
  resolved : R.armsWith l a r body rows = .ok clauses
  covers : Covers clauses
  arities : TupleArity.Consistent rows.arities

def admitWith (R : Resolver M n) (l : Locals n) (a r : Ty n) (body : Surface.Pattern → Resolver.Body F r)
    (rows : Rows) (span : Surface.Span) : Result (RowMatrix R l a r body rows) :=
  (TupleArity.check span rows.arities).bind fun arities =>
  match h : R.armsWith l a r body rows with
  | .error e => .error e
  | .ok cs =>
    if ok : covered cs = true then .ok ⟨cs, h, covered_sound ok, arities.down⟩
    else Elaboration.reject span "pattern coverage unproved"

/-- A uniform body callback is the special case independent of the row. -/
abbrev Matrix (R : Resolver M n) (l : Locals n) (a r : Ty n) (body : Resolver.Body F r)
    (rows : Rows) := RowMatrix R l a r (fun _ => body) rows

def admit (R : Resolver M n) (l : Locals n) (a r : Ty n) (body : Resolver.Body F r)
    (rows : Rows) (span : Surface.Span) : Result (Matrix R l a r body rows) :=
  admitWith R l a r (fun _ => body) rows span

variable {R : Resolver M n} {body : Surface.Pattern → Resolver.Body F r} {rows : Rows}

def RowMatrix.atInput (m : RowMatrix R l a r body rows) (u : Term F l.ctx a) : Term F l.ctx r :=
  compileTotal R.data u m.clauses m.covers

/-- Resolve every RHS *before* introducing the unnamed argument. Shift only the
abstracted bodies. No synthetic identifier enters source lookup. -/
def RowMatrix.fn (m : RowMatrix R l a r body rows) : Term F l.ctx (.arr a r) :=
  let c := m.clauses.head m.covers.ne_nil
  let shift := Directives.Inline.shift l.ctx a
  let u : Term F (l.ctx.push a) a := .var 0
  let fallback := c.pat.feed u (rename shift (c.pat.close l c.body))
  .lam (compileWith R.data (fun t => rename shift t) u fallback m.clauses).value

/-- Positive arity. The last parameter is never wrapped in a unary tuple. -/
def packed : {k : Nat} → Ctx n (k + 1) → Ty n
  | 0, ts => ts 0
  | _+1, ts => .prod (ts 0) (packed (Fin.tail ts))

def pack (δ : TyEnv n) : {k : Nat} → (ts : Ctx n (k + 1)) → Env δ ts → Val δ (packed ts)
  | 0, _, xs => xs 0
  | _+1, ts, xs => (xs 0, pack δ (Fin.tail ts) (Fin.tail xs))

/-- Turn a single decision on a product into a curried Core function. -/
def currier (D : Includes M Data.model) (r : Ty n) :
    {d k : Nat} → {Γ : Ctx n d} → (ts : Ctx n (k + 1)) →
    Term F Γ (.arr (.arr (packed ts) r) (Ty.arrows ts r))
  | _, 0, _, _ => .lam (.var 0)
  | _, _+1, _, ts =>
    .lam (.lam (.app (currier D r (Fin.tail ts)) (.lam (.app (.var 2)
      (.app (.app ((Data.pair (ts 0) (packed (Fin.tail ts))).map D.hom) (.var 1)) (.var 0))))))

def RowMatrix.curried {ts : Ctx n (k + 1)} (m : RowMatrix R l (packed ts) r body rows) :
    Term F l.ctx (Ty.arrows ts r) :=
  .app (currier R.data r ts) m.fn

namespace Matrix
variable {body : Resolver.Body F r} (m : Matrix R l a r body rows)

abbrev clauses := RowMatrix.clauses m
theorem resolved : R.arms l a r body rows = .ok m.clauses := RowMatrix.resolved m
theorem covers : Covers m.clauses := RowMatrix.covers m
theorem arities (m : Matrix R l a r body rows) : TupleArity.Consistent rows.arities := RowMatrix.arities m

abbrev atInput (u : Term F l.ctx a) := RowMatrix.atInput m u
abbrev fn := RowMatrix.fn m
abbrev curried {ts : Ctx n (k + 1)} (m : Matrix R l (packed ts) r body rows) :=
  RowMatrix.curried m
end Matrix

/-- Source names resolve through the linker's file-local namespace. -/
structure Context (M : Model F) (n : Nat) where
  resolver : Resolver M n
  lists : Includes M Lists.model
  ns : Elaboration.Namespace
  lookup : Elaboration.Key → Option (Elaboration.Entry F)

end Silmaril.Logic.Lem.Pattern.Expression
