module

public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Dictionary

/-! # References to methods and qualified families under symbolic binders -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Adapter.Constrained
open Elaboration (Namespace World Key Check reject components)
open Classes (Requirement)
open Core (Term Ref NumExpr)

variable {s : Source.Signature} {F : Core.Fragment}

abbrev Use (F : Core.Fragment) (s : Source.Signature) :=
  Global (Classes.source F) s.params.types.length s.scheme.ranges

def useFamily (q : Signature) (f : Core.Hom q.lower.scheme.fragment F)
    (τ : Fin q.plain.params.types.length → s.params.Ty)
    (σ : Fin q.plain.params.sizes.length → NumExpr s.params.sizes.length)
    (valid : ∀ ν, Satisfies s.scheme.ranges ν → Satisfies q.plain.scheme.ranges (fun i => (σ i).eval ν)) :
    Use F s :=
  ⟨q.plain.scheme.body.subst τ σ, fun ν ok =>
    let μ := fun i => (σ i).eval ν
    let sym := Classes.Symbol.qualified (q.instanceAt μ) (symbol q f μ (valid ν ok))
    ⟨⟨_, sym, fun i => (τ i).erase ν⟩, (Ty.erase_subst _ τ σ ν).symm⟩⟩

structure Scope (w : World) where
  visible : Namespace
  ctx : Classes.Adapter.Context
  table : Table
  entries : List (Classes.Entry w.frag)
  installed : Classes.Adapter.Installed w ctx.factories entries

variable {w : World} (b : Scope w) (ps : Slots s)

inductive Refers (path : Surface.Path) : Use w.frag s → Prop where
  | method {x e} (τ : Fin e.1.arity → s.params.Ty) :
      b.visible.Resolves (components path) x → Classes.Adapter.Exposes w b.ctx x e →
      Classes.Link.tagged e = true → TupleShape.clear e.1.body → Refers path (.ofEntry e τ)
  | sized {x q f τ σ valid} : b.visible.Resolves (components path) x →
      b.table.lookup x = some q → w.familyAt x = some (family q f) →
      (∀ ν, TupleShape.clear (q.plain.scheme.body.erase ν)) → Refers path (useFamily q f τ σ valid)

def AtUse (ls : Source.Locals s) (u : Use w.frag s) (ν : Assignment s.params.sizes.length)
    (ok : Satisfies s.scheme.ranges ν) (t : Term w.frag (Source.ctx ls ν) (u.type.erase ν)) : Prop :=
  let ref := u.atSize ν ok
  Classes.Translates w.data b.entries (Classes.Adapter.keep _) (bindings ps ls ν) (ref.val.term ref.property) t

inductive Inserted (ls : Source.Locals s) (path : Surface.Path) :
    (a : s.params.Ty) → Expr w.frag s.scheme.ranges (Source.ctx ls) a → Prop where
  | mk (u : Use w.frag s) {ts} : Refers b path u → (∀ ν ok, AtUse b ps ls u ν ok (ts ν ok)) →
      Inserted ls path u.type (.leaf ts)

def resolution : Source.Resolution w.frag s where
  ns := b.visible
  valid path g k := KeyReference w.frame b.visible path g k ∧
    ∃ x, b.visible.Resolves (components path) x ∧ b.table.lookup x = none ∧
      Classes.Adapter.reserved b.visible (.ident path) = false
  inserted := Inserted b ps
  numeral := Lifted w.frame b.visible

variable {ls : Source.Locals s} {p : Surface.Path}

def insertAt (ν : Assignment s.params.sizes.length) (r : Ref (Classes.source w.frag) s.params.types.length)
    {a} (eq : r.type = a)
    (ds : ∀ i, Dictionary b.entries (bindings ps ls ν) ((Classes.Symbol.signature r.sym).goals r.args i)) :
    {t : Term w.frag (Source.ctx ls ν) a //
      Classes.Translates w.data b.entries (Classes.Adapter.keep _) (bindings ps ls ν) (r.term eq) t} :=
  match a, eq with
  | _, rfl => ⟨Classes.Symbol.lower w.data r.sym r.args (fun i => (ds i).val),
    .global _ _ _ _ _ (fun i => (ds i).property)⟩

/-- An authorized method or type-qualified family in the incoming
scope, with the selected dictionary trees at every admissible size. -/
structure Overload (ls : Source.Locals s) (p : Surface.Path) where
  head : Use w.frag s
  refers : Refers b p head
  args : ∀ ν ok, let r := (head.atSize ν ok).val
    ∀ i, Dictionary b.entries (bindings ps ls ν) (r.sym.signature.goals r.args i)

variable {b ps} in
def Overload.at (u : Overload b ps ls p) (ν) (ok : Satisfies s.scheme.ranges ν) :
    {t // AtUse b ps ls u.head ν ok t} :=
  insertAt b ps ν _ (u.head.atSize ν ok).property (u.args ν ok)

variable {b ps} in
def Overload.expr (u : Overload b ps ls p) : Expr w.frag s.scheme.ranges (Source.ctx ls) u.head.type :=
  .leaf fun ν ok => (u.at ν ok).val

def overload (sample : Assignment s.params.sizes.length) (fuel : Nat)
    (ls : Source.Locals s) (p : Surface.Path) (ex : Source.Expected s.params.Ty)
    (key : Key) (hk : b.visible.Resolves (components p) key) : Check (Overload b ps ls p) := do
  let sp := p.root.span
  match h : b.table.lookup key with
  | some q =>
    match hf : w.familyAt key with
    | none => reject sp "no preceding definition of qualified numeric family"
    | some a =>
      let some ⟨f, eq⟩ := recover q a | reject sp "qualified family changed type"
      let clear ← Classes.Adapter.requireClear sp (TupleShape.clear (q.plain.scheme.body.erase (fun _ => 0)))
      let m ← select q.plain.scheme s.scheme.ranges (observe q.plain.scheme.body ex) sp
      let ds ← Elaboration.gather fun i => prepare ps ls b.entries sample sp fuel (q.needs.get i) m.types
      let u := useFamily q f m.types m.sizes m.admitted
      return ⟨u, .sized hk h (eq ▸ hf)
        (fun ν => (TupleShape.Symbolic.clear_erase _ ν _).trans clear.down), fun ν ok i => ds i ν ok⟩
  | none =>
    let some ⟨e, he⟩ := Classes.Adapter.expose w b.ctx key | reject sp "missing overloaded symbol"
    if tagged : Classes.Link.tagged e then
      let clear ← Classes.Adapter.requireClear sp (TupleShape.clear e.1.body)
      let scheme : Scheme e.1.arity 0 := ⟨[], Ty.ofCore .param e.1.body⟩
      let m ← select scheme s.scheme.ranges (observe scheme.body ex) sp
      let needs := Classes.Symbol.needs e.2
      let ds ← Elaboration.gather fun i => prepare ps ls b.entries sample sp fuel (needs.get i) m.types
      let u : Use w.frag s := .ofEntry e m.types
      return ⟨u, .method m.types hk he tagged clear.down, fun ν ok i => ds i ν ok⟩
    else reject sp "missing class information for overloaded symbol"

/-- Both kinds of reference check the original observations at the
plain scheme. The dictionary prefix is invisible to type inference. -/
def identifier (sample : Assignment s.params.sizes.length) (fuel : Nat)
    (ls : Source.Locals s) (p : Surface.Path) (ex : Source.Expected s.params.Ty) :
    Check (Source.Grouped (resolution b ps) ls (.ident p)) :=
  let sp := p.root.span
  match free : ls.findFinIdx? (fun x => x.1 == p.root.val) with
  | some i =>
    if plain : p.rest = [] then .ok ⟨_, none, Source.var ls i, .var plain free⟩
    else reject sp "unsupported projection on a local"
  | none => do
    let ⟨key, hk⟩ ← b.visible.resolve sp (components p)
    if plain : b.table.lookup key = none ∧ Classes.Adapter.reserved b.visible (.ident p) = false then
      let reserved := fun y => w.rules.any fun r => r.reserved b.visible (.ident y)
      let ⟨g, k, hg⟩ ← resolveGuarded w.frame b.visible s reserved p ex
      return ⟨_, k, g.expr, .global free ⟨hg, key, hk, plain⟩⟩
    else
      let u ← overload b ps sample fuel ls p ex key hk
      return ⟨_, none, u.expr, .inserted free (.mk u.head u.refers (fun ν ok => (u.at ν ok).property))⟩

end Silmaril.Logic.Lem.Numeric.Adapter.Constrained
