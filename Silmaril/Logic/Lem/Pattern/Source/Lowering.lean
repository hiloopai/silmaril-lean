module

public import Silmaril.Logic.Lem.Pattern.Source.Defs
public import Silmaril.Logic.Lem.Pattern.Partial.Parameter.Thms
public import Silmaril.Logic.Lem.Reconstruction.Expression.Profiles

/-! # Emitting Core from typed pattern sites -/

@[expose] public section
namespace Silmaril.Logic.Lem.Pattern.Source
open Core Linker Reconstruction.Expression

variable {D : TypeModel} {O : @Observations D} {F : Fragment} {M : Model F}
  {ps : List String} {l : Locals ps.length} {a r : Ty ps.length}
  {R : Resolver M ps.length} {rows : Pattern.Expression.Rows}

def Arms.clause (A : Arms R l a rows) (bs : ∀ i, (A.sites r i).Code F) (i : Fin rows.length) :
    Clause M l a r :=
  ⟨A.pat i, A.linear i, (scope _).property.inward (bs i)⟩

def Arms.clauses (A : Arms R l a rows) (bs : ∀ i, (A.sites r i).Code F) : List (Clause M l a r) :=
  List.ofFn (A.clause bs)

/-- Interpret an emitted child in the context of its own syntax. -/
def premise (q : Site ps) (u : q.Code F) : Elaboration.Premise F ps :=
  ⟨q.locals,q.ctx,q.node,q.type,u⟩

def premises {n : Nat} (qs : Fin n → Site ps) (bs : ∀ i, (qs i).Code F) :=
  List.ofFn fun i => premise (qs i) (bs i)

/-- The same fallback as `RowMatrix.fn` on a covered matrix, without
requiring a single elaboration callback to produce all children. -/
def functionCode {k} (R : Resolver M ps.length) (L : Includes M Lists.model) (ts : Ctx ps.length (k+1))
    (cs : List (Clause M l (Pattern.Expression.packed ts) r)) : Term F l.ctx (Ty.arrows ts r) :=
  if h : covered cs then
    let c := cs.head (covered_sound h).ne_nil
    let shift := Directives.Inline.shift l.ctx (Pattern.Expression.packed ts)
    let u : Term F (l.ctx.push (Pattern.Expression.packed ts)) _ := .var 0
    let d := c.pat.feed u (Indreln.Binders.rename shift (c.pat.close l c.body))
    .app (Pattern.Expression.currier R.data r ts)
      (.lam (compileWith R.data (fun t => Indreln.Binders.rename shift t) u d cs).value)
  else Partial.Parameter.curried R L ts cs

/-- Use the existing ordered compiler. The strict policy separately
requires that its completion branch is unreachable. -/
def code (L : Includes M Lists.model) : Handler (Form R) (Site.Code F)
  | _, _, _, .input s _ A, children =>
    s.outward (Partial.atInput R L ((scope _).property.inward (children 0)) (A.clauses fun i => children i.succ))
  | _, _, _, .function s ts _ A, children =>
    s.outward (functionCode R L ts (A.clauses children))

/-- Local lets need a match at each visited input. All other strict
forms require a match on the entire argument type. -/
def strict : Condition (Form R) F
  | _, _, _, .input (e := e) _ _ A, children =>
    match e with
    | .letIn .. => ∀ δ ρ, A.Hits δ ρ ((children 0).eval M δ (toScope (scope _).property δ ρ))
    | _ => A.Exhaustive
  | _, _, _, .function _ _ _ A, _ => A.Exhaustive

end Silmaril.Logic.Lem.Pattern.Source
