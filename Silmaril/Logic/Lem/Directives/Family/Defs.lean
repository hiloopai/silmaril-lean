module

public import Silmaril.Logic.Lem.Directives.Linker.Declaration
public import Silmaril.Logic.Lem.Reconstruction.Expression.Defs
public import Silmaril.Logic.Lem.Datatype.Adapter.Expression.Indexed.Defs
public import Silmaril.Logic.Lem.Core.Curried.Thms
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch

/-! # Types of Lem's declared constructor families and optional case functions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Family
open Core
open Elaboration (Namespace Key TypeIn)
open Reconstruction.Expression (Lookup)
open Datatype.Adapter (resultType argumentTypes)

variable {n m k : Nat} {F : Fragment}

/-- Argument positions stay separate even when a field is a product or a function. -/
structure Layout (n k : Nat) where
  carrier : Ty n
  exhaustive : Bool
  count : Fin k → Nat
  fields : (i : Fin k) → Ctx n (count i)

namespace Layout
variable (l : Layout n k)

def specialize (σ : Fin n → Ty m) : Layout m k :=
  ⟨l.carrier.subst σ, l.exhaustive, l.count, fun i j => (l.fields i j).subst σ⟩

def branch (r : Ty n) (i : Fin k) := Ty.arrows (l.fields i) r

/-- An inexhaustive family takes one more argument, a value of the result type. -/
def finish (exhaustive : Bool) (r : Ty n) := if exhaustive then r else r.arr r

def caseType (r : Ty n) := l.carrier.arr (Ty.arrows (l.branch r) (finish l.exhaustive r))

/-- Check once at a fresh parameter, independent of all parameters of the input. -/
def genericCase := (l.specialize (fun i => .param i.succ)).caseType (.param 0)

end Layout

/-- Do not reinterpret visible dictionary or size constraints as fields.
Where a lexical scheme key is available it must describe this same scheme. -/
def plain (ns : Namespace) (p : Surface.Path) (k : Key) (s : Scheme) : Bool :=
  let tag := k.dropLast ++ [Classes.Adapter.qualifiedTag (k.getLast?.getD "")]
  !Classes.Adapter.hasMetadata tag ns && TupleShape.clear s.body &&
    (ns.schemeBinding k).all (fun b => (b.at? s).isSome) &&
    (Linker.sources ns p k).all fun d => match d with
      | .spec _ _ ty => ty.quant.all fun q =>
        q.classes.isEmpty && q.ranges.isEmpty && (Linker.typeFormals q.params).isSome
      | _ => true

/-- A resolved operation and the original declaration scheme. -/
structure Operation (get : Lookup F) (ns : Namespace) (p : Surface.Path) (n : Nat) where
  key : Key
  address : Linker.Address ns .function p key
  ref : Ref F n
  found : get key = some ⟨ref.scheme, ref.sym⟩
  ordinary : plain ns p key ref.scheme

def visible (a : Ty n) (i : Fin n) : Bool := (Elaboration.argumentAt i a a).isSome

structure Constructor (get : Lookup F) (ns : Namespace) (p : Surface.Path) (a : Ty n)
    extends Operation get ns p n where
  determined : ∀ i, visible (resultType ref.scheme.body) i
  fields : List (Ty n)
  arity : fields.length = (argumentTypes ref.scheme.body).length
  typed : ref.type = Ty.arrows fields.get a

/-- Strip the *original* arrows before specializing. The result must be
a variable absent from the scrutinee. All other parameters must be determined there. -/
def caseScheme (l : Layout n k) (s : Scheme) : Bool :=
  match s.body, resultType s.body with
  | .arr a rest, .param v =>
    let bs := argumentTypes rest
    let widths := List.ofFn l.count ++ if l.exhaustive then [] else [0]
    bs.map (fun b => (argumentTypes b).length) == widths &&
      bs.all (fun b => decide (resultType b = .param v)) &&
      decide (∀ i, visible a i = (i != v))
  | _, _ => false

structure Eliminator (get : Lookup F) (ns : Namespace) (p : Surface.Path) (l : Layout n k)
    extends Operation get ns p (n+1) where
  generic : caseScheme l ref.scheme
  typed : ref.type = l.genericCase

variable {get : Lookup F} {ns : Namespace} {ps : List Surface.Path} {a : Ty n}

def layout (ex : Bool) (cs : (i : Fin ps.length) → Constructor get ns (ps.get i) a) : Layout n ps.length :=
  ⟨a, ex, fun i => (cs i).fields.length, fun i => (cs i).fields.get⟩

/-- The witnesses belong to this exact selected surface node and its preceding namespace. -/
structure Checked (target : Surface.Target) (get : Lookup F) (ns : Namespace) (d : Surface.DeclNode) where
  targets : Surface.Targets
  exhaustive : Bool
  subject : Surface.Path
  formals : List Surface.Param
  paths : List Surface.Path
  casePath : Option Surface.Path
  source : d = .directive (.patternMatch targets exhaustive subject formals paths casePath)
  selected : Elaboration.selected target targets
  key : Key
  address : Linker.Address ns .ty subject key
  params : List String
  ordinary : Linker.typeFormals formals = some params
  distinct : params.Nodup
  carrier : Ty params.length
  clear : TupleShape.clear carrier
  formed : TypeIn ns params (Linker.appliedSource subject params) carrier
  members : (i : Fin paths.length) → Constructor get ns (paths.get i) carrier
  unique : (List.ofFn fun i => (members i).key).Nodup
  caseFn : (p : Surface.Path) → casePath = some p → Eliminator get ns p (layout exhaustive members)

variable {target : Surface.Target} {d : Surface.DeclNode}

abbrev Checked.layout (q : Checked target get ns d) := Family.layout q.exhaustive q.members

/-- Recover the ordinary directive metadata in source order. -/
def Checked.family (q : Checked target get ns d) : Directives.Family :=
  ⟨q.exhaustive, q.formals, List.ofFn fun i => (q.members i).key,
    match h : q.casePath with | none => none | some p => some (q.caseFn p h).key⟩

end Silmaril.Logic.Lem.Directives.Family
