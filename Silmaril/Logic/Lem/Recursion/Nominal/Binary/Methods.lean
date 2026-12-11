module

public import Silmaril.Logic.Lem.Recursion.Nominal.Binary.Source
public import Silmaril.Logic.Lem.Classes.Adapter.Defs

/-! # Infer one nominal constraint and elaborate both original operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Binary
open Core Elaboration
open Classes.Adapter (Inventory dictionaryName)

structure Profile where
  param : String
  cls : Classes.Class
  index : cls.Field
  result : Ty 1

abbrev Profile.req (p : Profile) : Classes.Requirement 1 := ⟨p.cls, 0⟩
abbrev Profile.dict (p : Profile) := p.req.goal.dict
abbrev Profile.qualified (p : Profile) (a : Tree) : Classes.Qualified :=
  ⟨⟨1, a.self.arr p.result⟩, [p.req]⟩

/-- Either infer the prefix at a fresh name or check the entire frozen
class specification, including the class identity. -/
inductive Basis (info : Inventory) (s : Scope) (fn : String) (a : Tree) (p : Profile) : Prop
  | fresh : s.available fn → s.visible.values.lookup fn = none → info.specs.lookup (s.key fn) = none → Basis info s fn a p
  | signed : s.visible.values.lookup fn = some (s.key fn) →
    info.specs.lookup (s.key fn) = some ([p.param], p.qualified a) →
    s.pending.lookup fn = some ⟨[p.param], (p.qualified a).lower.body⟩ → Basis info s fn a p

def basis? (info : Inventory) (s : Scope) (fn : String) (a : Tree) (p : Profile) :
    Option (PLift (Basis info s fn a p)) :=
  if h : s.available fn ∧ s.visible.values.lookup fn = none ∧ info.specs.lookup (s.key fn) = none then
    some ⟨.fresh h.1 h.2.1 h.2.2⟩
  else if h : s.visible.values.lookup fn = some (s.key fn) ∧
      info.specs.lookup (s.key fn) = some ([p.param], p.qualified a) ∧
      s.pending.lookup fn = some ⟨[p.param], (p.qualified a).lower.body⟩ then
    some ⟨.signed h.1 h.2.1 h.2.2⟩
  else none

def Annotated (ns : Namespace) (x : String) (a : Ty 1) : Option Surface.Ty → Prop
  | none => True
  | some u => TypeIn ns [x] u.val a

def annotation? (ns : Namespace) (x : String) (a : Ty 1) :
    (u : Option Surface.Ty) → Option (PLift (Annotated ns x a u))
  | none => some ⟨trivial⟩
  | some u => do
    let z ← (lowerTypeIn ns [x] 256 u).toOption
    if eq : z.val = a then return ⟨eq ▸ z.property⟩ else none

structure Signature (info : Inventory) (s : Scope) (a : Tree) (c : Clause) (p : Profile) : Prop where
  basis : Basis info s c.fn a p
  valid : (p.qualified a).Valid
  method : ∃ k, s.visible.Resolves (components c.method) k ∧
    info.context.methods.lookup k = some ⟨p.cls, p.index⟩
  domain : (p.cls.methods.get p.index).2 = Tree.method p.result
  clear : TupleShape.clear p.result
  input : Annotated s.visible p.param a.self c.input
  result : Annotated s.visible p.param p.result c.result

def profile? (info : Inventory) (s : Scope) (a : Tree) (c : Clause) :
    Option {p // Signature info s a c p} := do
  let ⟨k, hit⟩ ← (s.visible.resolve c.method.root.span (components c.method)).toOption
  let ⟨⟨cls, i⟩, atKey⟩ ← (info.context.methods.lookup k).attach
  let .arr _ y := (cls.methods.get i).2 | none
  let ps := (info.specs.lookup (s.key c.fn)).map Prod.fst
  let x := (ps.getD (Annotation.types (c.input.toList ++ c.result.toList))).headD "a"
  let p : Profile := ⟨x, cls, i, y⟩
  if ok : (p.qualified a).Valid ∧ (cls.methods.get i).2 = Tree.method y ∧ TupleShape.clear y then
    let ⟨bs⟩ ← basis? info s c.fn a p
    let ⟨arg⟩ ← annotation? s.visible x a.self c.input
    let ⟨res⟩ ← annotation? s.visible x y c.result
    return ⟨p, bs, ok.1, ⟨k, hit, atKey⟩, ok.2.1, ok.2.2, arg, res⟩
  else none

variable (w : World) (info : Inventory) (ns : Namespace) (p : Profile)

/-- The lexical instance table and the given dictionary belong to this
clause. Use the ordinary ordered resolution and translation judgment. -/
def Method (path : Surface.Path) (a : Ty 1) :=
  {e : Term w.frag (one p.dict) a // Classes.Adapter.Expression w info.context ns [p.param]
    [dictionaryName p.req] (one p.dict) (.ident path) a e}

def resolve (path : Surface.Path) (a : Ty 1) : Check (Method w info ns p path a) := do
  let e : Surface.Expr := ⟨path.root.span, .ident path⟩
  let ls := [dictionaryName p.req]
  let v := Classes.Link.view w (info.context.names w)
  let some u := resolveExpr v ns 8 ls e | reject e.span "missing tree fold operation"
  let ⟨b, term⟩ ← Classes.Adapter.checkExpr w info.context ns [p.param] ls (one p.dict) e 256 u (some a)
  if h : b = a then return h ▸ term else reject e.span "inconsistent tree fold operation"

structure Methods (s : Scope) (a : Tree) (c : Clause) where
  profile : Profile
  checked : Signature info s a c profile
  leaf : Method w info s.visible profile c.method (Tree.method profile.result)
  node : Method w info s.visible profile c.op (Tree.join profile.result)

def methods (s : Scope) (a : Tree) (c : Clause) : Check (Methods w info s a c) := do
  let some ⟨q, h⟩ := profile? info s a c | reject c.method.root.span "incompatible tree fold signature or constraint"
  let m ← resolve w info s.visible q c.method (Tree.method q.result)
  let op ← resolve w info s.visible q c.op (Tree.join q.result)
  return ⟨q, h, m, op⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Binary
