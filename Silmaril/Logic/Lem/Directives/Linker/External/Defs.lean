module

public import Silmaril.Logic.Lem.Directives.Linker.Body
public import Silmaril.Logic.Lem.Directives.Inline.Thms
public import Silmaril.Logic.Lem.Directives.Linker.External.Format

/-! # Open backend declarations in their original lexical scope -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.External
open Core Elaboration

/-- Use the same reserved names as the library adapters. In particular,
a special printer must not mark the original definition for inlining. -/
def slot (sort : Bool) (key : Key) : Key :=
  key.dropLast ++ [(if sort then "sorts " else "target_rep ") ++ key.getLastD ""]

def publication (sort : Bool) (key : Key) : Publication :=
  annotateKey (slot sort key)

variable (t : Surface.Target) (s : Scope) (d : Surface.DeclNode)

open Datatype.Source (Kind)

/-- Read the declaration's parameter order even for mixed heads.
Only homogeneous order can be recovered from arities alone. -/
def order (ns : Namespace) (id : Surface.Path) (c : TypeCtor) : Option (List Kind) :=
  match ns.typeBindingAt (components id) with
  | some e =>
    if e.params.head c.modulePath c.name = c ∧ e = e.params.nominal c.modulePath c.name then
      some e.params.order
    else none
  | none =>
    if c.numArity = 0 then some (List.replicate c.arity .ty)
    else if c.arity = 0 then some (List.replicate c.numArity .length)
    else none

def positions (ks : List Kind) (kind : Kind) : List Nat :=
  (List.range ks.length).filter fun i => decide (ks[i]? = some kind)

def sortsOK (head : TypeCtor) (ks : List Kind) (ss : List (Option String)) : Prop :=
  (positions ks .ty).length = head.arity ∧ (positions ks .length).length = head.numArity ∧
    ss.length ≤ ks.length ∧ some "" ∉ ss

instance (c ks ss) : Decidable (sortsOK c ks ss) := by unfold sortsOK; infer_instance

def free (ns : Namespace) (id : Surface.Path) (k : Key) : Bool :=
  !(sources ns id k).any fun
    | .directive (.sorts dst ..) | .directive (.termRep dst ..) => dst == t
    | _ => false

structure Sorts where
  id : Surface.Path
  head : TypeCtor
  entries : List (Option String)
  original : d = .directive (.sorts t id entries)
  lookup : s.visible.typeAt (components id) = some head
  kinds : List Kind
  profile : order s.visible id head = some kinds
  count : sortsOK head kinds entries
  fresh : free t s.visible id (slot true (head.modulePath ++ [head.name]))

def Sorts.key {t s d} (a : Sorts t s d) := a.head.modulePath ++ [a.head.name]

structure Special where
  id : Surface.Path
  key : Key
  formals : List Surface.Name
  format : String
  operands : List Surface.Expr
  original : d = .directive (.termRep t .function id formals (.special format operands))
  lookup : s.visible.Resolves (components id) key
  formatOK : format ≠ "" ∧ (Format.split format.toList).2.length = operands.length
  distinct : formalsOK s.visible (formals.map variablePattern)
  fresh : locked t s.visible id key = false ∧ free t s.visible id (slot false key)

def Special.locals {t s d} (a : Special t s d) := a.formals.map (·.val)

structure Hole (F : Fragment) {n m} (Γ : Ctx n m) where
  expr : Surface.Expr
  type : Ty n
  term : Term F Γ type

variable {t s d}

/-- The source signature determines the formal types and residual
result, independently of the number, order and types of the holes. -/
structure Inputs (w : Frame) (a : Special t s d) where
  params : List String
  domains : Ctx params.length a.locals.length
  result : Ty params.length
  rigid : params = inferredNames params.length
  clear : TupleShape.clear (Ty.arrows domains result)
  holes : List (Hole w.frag domains)
  ordered : holes.map Hole.expr = a.operands

def Hole.premise {F} {s : Scope} {ps ls : List String} {Γ : Ctx ps.length ls.length}
    (h : Hole F Γ) : DeclPremise F := ⟨s.visible, ps, ls, Γ, h.expr.val, h.type, h.term⟩

variable {a : Special t s d} {w : Frame} (p : Inputs w a)

def Inputs.premises := p.holes.map (Hole.premise (s := s))
def Inputs.types (i : Fin p.holes.length) := (p.holes.get i).type
def Inputs.args : Inline.Sub w.frag p.types p.domains := fun i => (p.holes.get i).term

def Inputs.Checked {w : World} (p : Inputs w.frame a) : Prop :=
  ∀ x ∈ p.premises, DeclPremise.Lowered (w := w) x

def Inputs.scheme : Scheme := ⟨p.params.length, Ty.arrows p.domains p.result⟩

/-- A live, ordinary subject at the public scheme, without additional
dictionary inputs. Syntax-only checks need no such runtime symbol. -/
structure Printer (w : Frame) (a : Special t s d) extends Inputs w a where
  symbol : w.frag.Const ⟨params.length, Ty.arrows domains result⟩
  found : w.lookup a.key = some ⟨_, symbol⟩

def Noted (w v : Frame) : Prop :=
  ∃ x : w.Note, v = {w with notes := x :: w.notes}

/-- Syntax admission records an external obligation. Neither kind of
declaration can add a value, replace a body or change the model. -/
def rules (t : Surface.Target) : Rules where
  target := t
  Note := Key
  declaration w s d pub v :=
    ∃ a : Sorts t s d.val, pub = publication true a.key ∧ Noted w v
  declarationStep w s d pub v cs :=
    ∃ (a : Special t s d.val) (p : Printer w a),
      pub = publication false a.key ∧ Noted w v ∧ cs = p.premises

end Silmaril.Logic.Lem.Directives.Linker.External
