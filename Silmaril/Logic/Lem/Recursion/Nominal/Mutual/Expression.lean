module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Defs
public import Silmaril.Logic.Lem.Recursion.Nominal.Predicate.Source

/-! # Binding a recursive call to a declared child

Whole calls and List.map callbacks are replaced by local functions.
All other operations, including the surrounding List.concat and
append, stay in the original namespace for ordinary type checking.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual
open Elaboration Surface
open Traversal (calls localName childBinders)
open Ranked.Accumulator (grouped)

variable {a : Family} {i : a.Id} {c : a.G.Tag i}

structure Names (a : Family) (i : a.Id) (c : a.G.Tag i) where
  pre : Fin a.pre.length → String
  parent : String
  field : a.G.Slot i c → String

namespace Names
variable (u : Names a i c)

def slots (_ : Names a i c) : List (Local a i c) :=
  (List.finRange _).map .parameter ++
  (List.finRange _).flatMap fun j => .field j :: (Read.choices a (a.G.field i c j)).map (.call j)

def suffix : {s : Datatype.Field a.H} → Read a s → String
  | _, .keep .. => "k"
  | _, _ => ""

def spelling : Local a i c → String
  | .parameter k => u.pre k
  | .field j => u.field j
  | .call j r => "#child" ++ toString j.val ++ suffix r

def locals := u.slots.map u.spelling
def atSlot (j : Fin u.locals.length) := u.slots.get (j.cast (List.length_map ..))
abbrev ctx := fun j => (u.atSlot j).ty

def hidden := u.parent :: a.names ++ u.slots.filterMap fun x =>
  match x with | .call .. => some (u.spelling x) | _ => none

def all := u.parent :: a.names ++ u.locals
def args := List.ofFn u.pre

end Names

variable (ns : Namespace) (u : Names a i c)

def ident (span : Span) (x : String) : Expr := ⟨span, .ident ⟨⟨span, x⟩, []⟩⟩
def forward (span : Span) (x : String) (args : List String) : Expr :=
  args.foldl (fun e y => ⟨span, .app e (ident span y)⟩) (ident span x)

/-- Unchanged expressions cannot name a recursive function, the
scrutinee or an introduced local, even under a nested binder. -/
def plain (hidden : List String) : Nat → ExprNode → Bool
  | 0, _ => false
  | _+1, .ident p => !hidden.contains p.root.val
  | _+1, .lit _ => true
  | n+1, .app f x | n+1, .cons f x => plain hidden n f.val && plain hidden n x.val
  | n+1, .binop x op y => !hidden.contains op.val && plain hidden n x.val && plain hidden n y.val
  | n+1, .paren e | n+1, .block e | n+1, .lambda _ e | n+1, .typed e _ => plain hidden n e.val
  | n+1, .tuple es | n+1, .list es => es.all (fun e => plain hidden n e.val)
  | n+1, .cases (some e) rows => plain hidden n e.val && rows.all (fun r => plain hidden n r.2.val)
  | n+1, .ite b x y => plain hidden n b.val && plain hidden n x.val && plain hidden n y.val
  | _, _ => false

/-- A callback selects its bound child. If it reconstructs a pair,
the first position must still be the original label. -/
inductive Callback (fn : String) (e : Expr) : Bool → Bool → Prop where
  | forwarded : calls e fn u.args.reverse → Callback fn e false false
  | project {paired p body y labels} : grouped e.val = .lambda [p] body →
      childBinders ns paired p = some (y, labels) → (y :: labels ++ u.all).Nodup →
      calls body fn (y :: u.args.reverse) → Callback fn e paired false
  | keep {p body y label l r} : grouped e.val = .lambda [p] body →
      childBinders ns true p = some (y, [label]) → (y :: label :: u.all).Nodup →
      grouped body.val = .tuple [l, r] → localName l = some label → calls r fn (y :: u.args.reverse) →
      Callback fn e true true

def callback? (fn : String) (e : Expr) (paired keep : Bool) : Option (PLift (Callback ns u fn e paired keep)) :=
  match lam : grouped e.val with
  | .lambda [p] body =>
    match paired, keep with
    | paired, false =>
      match binds : childBinders ns paired p with
      | some (y, labels) =>
        if h : (y :: labels ++ u.all).Nodup ∧ calls body fn (y :: u.args.reverse) then
          some ⟨.project lam binds h.1 h.2⟩
        else none
      | none => none
    | true, true =>
      match binds : childBinders ns true p, rhs : grouped body.val with
      | some (y, [label]), .tuple [l, r] =>
        if h : (y :: label :: u.all).Nodup ∧ localName l = some label ∧ calls r fn (y :: u.args.reverse) then
          some ⟨.keep lam binds h.1 rhs h.2.1 h.2.2⟩
        else none
      | _, _ => none
    | false, true => none
  | _ =>
    match paired, keep with
    | false, false => if h : calls e fn u.args.reverse then some ⟨.forwarded h⟩ else none
    | _, _ => none

inductive MapCall (x fn : String) (paired keep : Bool) : ExprNode → Prop where
  | mk {p loc loc' cb xs} : a.maps → ns.Resolves (components p) ["List","map"] → p.root.val ∉ u.all →
      Callback ns u fn cb paired keep → localName xs = some x →
      MapCall x fn paired keep (.app ⟨loc, .app ⟨loc', .ident p⟩ cb⟩ xs)

def mapCall? (x fn : String) (paired keep : Bool) :
    (e : ExprNode) → Option (PLift (MapCall ns u x fn paired keep e))
  | .app ⟨_, .app ⟨_, .ident p⟩ cb⟩ xs => do
    let allowed ← if h : a.maps then some (PLift.up h) else none
    let k ← (ns.resolve p.root.span (components p)).toOption
    if h : k.val = ["List","map"] ∧ p.root.val ∉ u.all ∧ localName xs = some x then
      let call ← callback? ns u fn cb paired keep
      return ⟨.mk allowed.down (h.1 ▸ k.property) h.2.1 call.down h.2.2⟩
    else none
  | _ => none

def Uses (x : String) (e : Expr) : {s : Datatype.Field a.H} → Read a s → Prop
  | _, .direct k => calls e (a.fn k) (x :: u.args.reverse)
  | _, .each k => MapCall ns u x (a.fn k) false false (grouped e.val)
  | _, .snd _ k => MapCall ns u x (a.fn k) true false (grouped e.val)
  | _, .keep _ k => MapCall ns u x (a.fn k) true true (grouped e.val)

def uses? (x : String) (e : Expr) :
    {s : Datatype.Field a.H} → (r : Read a s) → Option (PLift (Uses ns u x e r))
  | _, .direct k => if h : calls e (a.fn k) (x :: u.args.reverse) then some ⟨h⟩ else none
  | _, .each k => mapCall? ns u x (a.fn k) false false (grouped e.val)
  | _, .snd _ k => mapCall? ns u x (a.fn k) true false (grouped e.val)
  | _, .keep _ k => mapCall? ns u x (a.fn k) true true (grouped e.val)

/-- Replace only the head of an exactly saturated parameter spine.
Argument expressions are unchanged and cannot contain recursive calls. -/
inductive Applied (fn slot : String) : Nat → Expr → Expr → Prop where
  | head {e} : localName e = some fn → Applied fn slot 0 e (ident e.span slot)
  | more {n l f g x fuel} : Applied fn slot n f g → plain u.hidden fuel x.val →
      Applied fn slot (n+1) ⟨l, .app f x⟩ ⟨l, .app g x⟩

def applied? (fn slot : String) : (n : Nat) → (e : Expr) → Option {y // Applied u fn slot n e y}
  | 0, e => if h : localName e = some fn then some ⟨_, .head h⟩ else none
  | n+1, ⟨_, .app f x⟩ => do
    let g ← applied? fn slot n f
    if h : plain u.hidden 256 x.val then return ⟨_, .more g.property h⟩ else none
  | _+1, _ => none

def Read.isDirect : {s : Datatype.Field a.H} → Read a s → Bool
  | _, .direct _ => true
  | _, _ => false

inductive Body : Expr → Expr → Prop where
  | unchanged {e fuel} : plain u.hidden fuel e.val → Body e e
  | child {e j r} : Local.call j r ∈ u.slots → TupleShape.clear r.yields → Uses ns u (u.field j) e r →
      Body e (forward e.span (u.spelling (.call j r)) u.args)
  | invoke {l f x j r g} : Local.call j r ∈ u.slots → r.isDirect →
      localName x = some (u.field j) →
      Applied u (a.fn r.target) (u.spelling (.call j r)) a.pre.length f g →
      Body ⟨l, .app f x⟩ g
  | ite {l p x y b v w} : Body p b → Body x v → Body y w → Body ⟨l, .ite p x y⟩ ⟨l, .ite b v w⟩
  | app {l f x g y} : Body f g → Body x y → Body ⟨l, .app f x⟩ ⟨l, .app g y⟩
  | binop {l op x y v w} : op.val ∉ u.hidden → Body x v → Body y w →
      Body ⟨l, .binop x op y⟩ ⟨l, .binop v op w⟩
  | paren {l x y} : Body x y → Body ⟨l, .paren x⟩ ⟨l, .paren y⟩

def child? (e : Expr) : Option {r // Body ns u e r} :=
  u.slots.attach.findSome? fun
    | ⟨.call j r, mem⟩ =>
      if clear : TupleShape.clear r.yields then
        (uses? ns u (u.field j) e r).map fun h => ⟨_, .child mem clear h.down⟩
      else none
    | _ => none

def invoke? (loc : Span) (f x : Expr) : Option {y // Body ns u ⟨loc, .app f x⟩ y} :=
  u.slots.attach.findSome? fun
    | ⟨.call j r, mem⟩ => do
      if h : r.isDirect ∧ localName x = some (u.field j) then
        let g ← applied? u (a.fn r.target) (u.spelling (.call j r)) a.pre.length f
        return ⟨g.val, .invoke mem h.1 h.2 g.property⟩
      else none
    | _ => none

def body? : Nat → (e : Expr) → Option {r // Body ns u e r}
  | 0, _ => none
  | n+1, e =>
    if h : plain u.hidden (n+1) e.val then some ⟨e, .unchanged h⟩ else
    child? ns u e <|> match e with
    | ⟨_, .paren x⟩ => (body? n x).map fun y => ⟨_, .paren y.property⟩
    | ⟨_, .ite p x y⟩ => do
      let b ← body? n p
      let v ← body? n x
      let w ← body? n y
      return ⟨_, .ite b.property v.property w.property⟩
    | ⟨l, .app f x⟩ => invoke? ns u l f x <|> do
      let g ← body? n f
      let y ← body? n x
      return ⟨_, .app g.property y.property⟩
    | ⟨_, .binop x op y⟩ => do
      let v ← body? n x
      let w ← body? n y
      if ok : op.val ∉ u.hidden then return ⟨_, .binop ok v.property w.property⟩ else none
    | _ => none

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual
