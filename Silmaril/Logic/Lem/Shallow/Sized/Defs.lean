module

public import Silmaril.Logic.Lem.Shallow.Focused
public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Mixed.Defs

/-! # Logical claims with a context that varies over all natural size assignments -/

@[expose] public section
namespace Silmaril.Logic.Lem.Shallow.Sized
open Elaboration

/-- The two sorts are disjoint. A repeated written name of the same sort
denotes the same slot throughout this claim. -/
def parameters (e : Surface.ExprNode) : Numeric.Source.Params :=
  let ps := Numeric.Source.partition (Numeric.Adapter.argsVars (Annotation.Source.node e))
  ⟨ps.types.eraseDups, ps.sizes.eraseDups⟩

abbrev signature (ps : Numeric.Source.Params) : Numeric.Source.Signature := ⟨ps, [], .bool⟩
abbrev Domains (ps : Numeric.Source.Params) := Numeric.Source.Locals (signature ps)

/-- Only an ascription or a domain of an ascribed function supplies a
binder type. Never look under a binder that could shadow the name.
The symbolic checker revisits the complete original matrix. -/
def evidence (ns : Namespace) (ps : Numeric.Source.Params) :
    Nat → Surface.ExprNode → Option ps.Ty → Option ps.Ty × Domains ps
  | 0, _, _ => (none, [])
  | n+1, e, expected =>
    let go := evidence ns ps n
    match e with
    | .ident ⟨x, []⟩ => (expected, expected.toList.map (x.val, ·))
    | .paren x | .block x => go x.val expected
    | .typed x t =>
      let a := (Numeric.Source.lowerTypeIn ns ps n t).toOption.map Subtype.val
      (a, (go x.val a).2)
    | .app f x =>
      let (a, ls) := go f.val none
      match a with
      | some (.arr b c) => (some c, ls ++ (go x.val (some b)).2)
      | _ => (none, ls ++ (go x.val none).2)
    | .ite c x y => (none, (go c.val none).2 ++ (go x.val none).2 ++ (go y.val none).2)
    | .binop x _ y => (none, (go x.val none).2 ++ (go y.val none).2)
    | .access x .. => (none, (go x.val none).2)
    | _ => (none, [])

def domains? (ns : Namespace) (ps : Numeric.Source.Params) (fuel : Nat)
    (names : List String) (body : Surface.ExprNode) : Option (Domains ps) := do
  let table := (evidence ns ps fuel body none).2
  names.mapM fun x => do
    let a ← table.lookup x
    guard (TupleShape.Symbolic.allowed false a)
    return (x, a)

/-- Closure uses every written unrestricted binder in source order.
There are no additional range or dictionary hypotheses. -/
structure Closes (ns : Namespace) (e : Surface.ExprNode) (ps : Numeric.Source.Params)
    (ls : Domains ps) (body : Surface.Expr) : Prop where
  scope : MatrixScope ns e (ls.map Prod.fst) body.val
  params : ps = parameters e
  sized : ps.sizes ≠ []
  distinct : ps.types.Nodup ∧ ps.sizes.Nodup
  determined : ∃ fuel, domains? ns ps fuel (ls.map Prod.fst) body.val = some ls

structure ClaimBody (w : World) (ns : Namespace) (e : Surface.ExprNode) where
  params : Numeric.Source.Params
  locals : Domains params
  matrix : Surface.Expr
  closes : Closes ns e params locals matrix
  checked : Numeric.Source.CheckedIn (Numeric.Adapter.resolution w.frame ns (signature params)) locals matrix.val .bool

structure Claim (w : World) where
  key : Key
  scope : Namespace
  kind : Surface.ClaimKind
  logical : kind ≠ .assertion
  source : Surface.Expr
  body : ClaimBody w scope source.val

def Claim.job {w} (q : Claim w) := Job.claim q.key q.scope q.kind q.source

theorem unrestricted {k} (ν : Numeric.Assignment k) : Numeric.Satisfies [] ν := fun _ h => nomatch h

/-- One physical job gives a family of ordinary sentences on a single
signature. No ground instance stands for the entire family. -/
def Claim.ground {w} (q : Claim w) (V : Core.Hom Numeric.Vector.fragment w.frag)
    (ν : Numeric.Assignment q.body.params.sizes.length) : Core.Sentence w.frag :=
  ⟨_, _, Numeric.Source.ctx q.body.locals ν, q.body.checked.term.lower w.data V ν (unrestricted ν)⟩

def Claim.sentences {w} (q : Claim w) (V : Core.Hom Numeric.Vector.fragment w.frag) :=
  Set.range (q.ground V)

variable {t : Surface.Target} {ss more : Sources} (d : Standard.Linked t ss)

/-- A terminal file of logical claims over the exact checked import
registry. Every selected job must be accounted for in order. -/
structure File where
  source : Surface.File
  parsed : parseSources more = .ok [source]
  name : String
  named : moduleName source = some name
  fresh : d.development.exports.lookup name = none
  ready : Ready d.development.exports source
  trace : Traced t (fileScope d.development.exports d.development.world source name) source.decls
  planned : traceLayout d.prepared.hooks.plan t (origin source) (4 * source.source.utf8ByteSize + 1)
    (fileScope d.development.exports d.development.world source name) source.decls = .ok trace
  unrestricted : nameRules d.development.exports source trace.selected.val.2 = []
  claims : List (Claim d.development.world)
  jobs : claims.map Claim.job = trace.selected.val.2

abbrev operations := (Reconstruction.Expression.Read.Mixed.standard d).vectors

abbrev File.lookup {d : Standard.Linked t ss} (file : File (more := more) d) (key : Key) := file.claims.find? (·.key == key)

variable {w : World} {T : Core.TypeModel}

/-- Interpret every size, pointed type argument and local in the
lexical model, before any later installation. -/
def Claim.holdsAt (q : Claim w) (hd : w.types = Numeric.Vector.types T) : Prop :=
  letI := Numeric.Vector.types T
  ∀ ν δ ρ, q.body.checked.term.eval (w.runtimeAt hd) ν (unrestricted ν) δ ρ = true

def Claim.Holds (q : Claim d.development.world) : Prop := q.holdsAt (operations d).types

/-- Transport one instantiated value at a time for kernel reduction. -/
def nativeModel (w : World) {D : Core.TypeModel} (hd : w.types = D) : @Core.Model D w.frag :=
  fun s x δ => cast (congrArg (fun T => @Core.Val _ T δ s.body) hd) (w.runtime s x δ)

theorem nativeModel_eq (w : World) {D : Core.TypeModel} (hd : w.types = D) :
    nativeModel w hd = w.runtimeAt hd := by cases hd; rfl

def Claim.curriedAt (q : Claim w) (hd : w.types = Numeric.Vector.types T) : Prop :=
  letI := Numeric.Vector.types T
  allArgs (fun _ : Fin q.body.params.sizes.length => Nat) fun ν =>
    ∀ δ, allArgs (fun i => Core.Val δ (Numeric.Source.ctx q.body.locals ν i)) fun ρ =>
      q.body.checked.term.eval (nativeModel w hd) ν (unrestricted ν) δ ρ = true

def Claim.curried (q : Claim d.development.world) : Prop := q.curriedAt (operations d).types

end Silmaril.Logic.Lem.Shallow.Sized
