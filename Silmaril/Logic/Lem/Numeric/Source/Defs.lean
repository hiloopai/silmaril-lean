module

public import Silmaril.Logic.Lem.Numeric.Vector.Defs
public import Silmaril.Logic.Lem.Elaboration.Signature.Defs

/-! # Explicit mixed-kind signatures in a visible Lem type namespace -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source

open Core (NumExpr)
open Elaboration (Check reject components)

/-- Read the source tree under a named numeric environment. -/
def lengthValue (env : String → Nat) : Surface.LengthNode → Nat
  | .var x => env x
  | .const v => v
  | .paren n => lengthValue env n.val
  | .plus x y => lengthValue env x.val + lengthValue env y.val
  | .times x y => lengthValue env x.val * lengthValue env y.val

def rangeHolds (env : String → Nat) : Surface.RangeConstraint → Prop
  | .fixed x y => lengthValue env x.val = lengthValue env y.val
  | .bounded x y => lengthValue env x.val ≥ lengthValue env y.val

inductive RangesOf (ns : List String) :
    List Surface.RangeConstraint → List (Constraint ns.length) → Prop
  | nil : RangesOf ns [] []
  | fixed {x y a b rs cs} : LengthOf ns x.val a → LengthOf ns y.val b → RangesOf ns rs cs →
      RangesOf ns (.fixed x y :: rs) (.eq a b :: cs)
  | bounded {x y a b rs cs} : LengthOf ns x.val a → LengthOf ns y.val b → RangesOf ns rs cs →
      RangesOf ns (.bounded x y :: rs) (.le b a :: cs)

def ranges (ns : List String) :
    (rs : List Surface.RangeConstraint) → Check {cs // RangesOf ns rs cs}
  | [] => .ok ⟨[], .nil⟩
  | .fixed x y :: rs => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    let ⟨cs, hc⟩ ← ranges ns rs
    return ⟨.eq a b :: cs, .fixed ha hb hc⟩
  | .bounded x y :: rs => do
    let ⟨a, ha⟩ ← length ns x
    let ⟨b, hb⟩ ← length ns y
    let ⟨cs, hc⟩ ← ranges ns rs
    return ⟨.le b a :: cs, .bounded ha hb hc⟩

def partition (ps : List Surface.Param) : Params where
  types := ps.filterMap fun p => match p with | .ty x => some x.val | _ => none
  sizes := ps.filterMap fun p => match p with | .length x => some x.val | _ => none

abbrev Params.Ty (p : Params) := Numeric.Ty p.types.length p.sizes.length

/-- The initial Lem constructor takes an element type followed by a length. -/
def vectorProfile : Datatype.Source.Profile := ⟨[.ty, .length], ["a"], ["n"]⟩

/-- Standalone clients see just the two initial nominal heads. -/
def initial : Elaboration.Namespace :=
  .table [] [] [] { types := [("vector", vectorHead), ("bit", bitHead)]
                    typeBindings := [("vector", vectorProfile.nominal [] "vector")] }

/-- Ambient slots after partitioning the two sorts of variables. The
callee's profile, in contrast, retains its original source order. -/
abbrev Params.profile (ps : Params) : Datatype.Source.Profile :=
  ⟨ps.types.map (fun _ => .ty) ++ ps.sizes.map (fun _ => .length), ps.types, ps.sizes⟩

/-- Interpret a visible type entry by specializing its lengths and then
substituting its ordinary arguments. This also interprets transparent aliases. -/
def bindingAt {ps : Params} (e : Datatype.Source.Entry)
    (args : List (Datatype.Source.Arg ps.profile)) (ok : Datatype.Source.Arg.Fits args e.params)
    (ν : Assignment ps.sizes.length) : Core.Ty ps.types.length :=
  (e.body.erase (fun i => ((Datatype.Source.Arg.lengths args).get (i.cast ok.lengths.symm)).eval ν)).subst
    (fun i => ((Datatype.Source.Arg.types args).get (i.cast ok.types.symm)).erase ν)

mutual

inductive TypeIn (ns : Elaboration.Namespace) (ps : Params) : Surface.TypeNode → ps.Ty → Prop
  | ordinary {t a} : Elaboration.TypeOf ps.types t a → TypeIn ns ps t (Ty.ofCore .param a)
  | bit {p} : ns.typeAt (components p) = some bitHead → TypeIn ns ps (.app p []) .bit
  | list {p t a} : components p = ["list"] → TypeIn ns ps t.val a → TypeIn ns ps (.app p [t]) (.list a)
  | named {p ts c sizes args} : ns.typeAt (components p) = some c →
      c.numArity = 0 → (h : c.arity = ts.length) →
      (∀ i, TypeIn ns ps (ts.get (i.cast h)).val (args i)) →
      TypeIn ns ps (.app p ts) (.named c sizes args)
  | prod {t u a b} : TypeIn ns ps t.val a → TypeIn ns ps u.val b → TypeIn ns ps (.tuple [t, u]) (.prod a b)
  | arr {t u a b} : TypeIn ns ps t.val a → TypeIn ns ps u.val b → TypeIn ns ps (.arrow t u) (.arr a b)
  | paren {t a} : TypeIn ns ps t.val a → TypeIn ns ps (.paren t) a

  | binding {p ts entry args a} : ns.typeBindingAt (components p) = some entry →
      TypeArgs ns ps ts args → (ok : Datatype.Source.Arg.Fits args entry.params) →
      (∀ ν, a.erase ν = bindingAt (ps := ps) entry args ok ν) → TypeIn ns ps (.app p ts) a

inductive TypeArgs (ns : Elaboration.Namespace) (ps : Params) :
    List Surface.Ty → List (Datatype.Source.Arg ps.profile) → Prop where
  | nil : TypeArgs ns ps [] []
  | ty {t a ts args} : TypeIn ns ps t.val a → TypeArgs ns ps ts args →
      TypeArgs ns ps (t :: ts) (.ty a :: args)
  | size {t x n ts args} : Elaboration.sizeArg t.val = some x → LengthOf ps.sizes x.val n →
      TypeArgs ns ps ts args → TypeArgs ns ps (t :: ts) (.length n :: args)

end

abbrev TypeOf := TypeIn initial

def ordinaryTypeIn (ns : Elaboration.Namespace) (ps : Params) (fuel : Nat) (t : Surface.Ty) :
    Check {a // TypeIn ns ps t.val a} := do
  let ⟨a, h⟩ ← Elaboration.lowerType ps.types fuel t
  return ⟨Ty.ofCore .param a, .ordinary h⟩

abbrev ordinaryType := ordinaryTypeIn initial

def nominalType (ns : Elaboration.Namespace) (ps : Params)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a})
    (p : Surface.Path) (ts : List Surface.Ty) :
    Check {a // TypeIn ns ps (.app p ts) a} :=
  match found : ns.typeAt (components p) with
  | none => reject p.root.span s!"unknown type {repr (components p)}"
  | some c =>
    if numeric : c.numArity = 0 then
      if arity : c.arity = ts.length then do
        let xs ← Elaboration.gather fun (i : Fin c.arity) => go (ts.get (i.cast arity))
        let sizes := fun (i : Fin c.numArity) => (i.cast numeric).elim0 (α := NumExpr ps.sizes.length)
        return ⟨.named c sizes (fun i => (xs i).1), .named found numeric arity (fun i => (xs i).2)⟩
      else reject p.root.span "type constructor arity mismatch"
    else reject p.root.span "unsupported numeric constructor or wrong argument kinds"

def typeArguments (ns : Elaboration.Namespace) (ps : Params)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a}) :
    (ts : List Surface.Ty) → Check {args // TypeArgs ns ps ts args}
  | [] => .ok ⟨[], .nil⟩
  | t :: ts =>
    match h : Elaboration.sizeArg t.val with
    | some x => do
      let ⟨n, hn⟩ ← length ps.sizes x
      let ⟨args, hs⟩ ← typeArguments ns ps go ts
      return ⟨.length n :: args, .size h hn hs⟩
    | none => do
      let ⟨a, ha⟩ ← go t
      let ⟨args, hs⟩ ← typeArguments ns ps go ts
      return ⟨.ty a :: args, .ty ha hs⟩

/-- A singleton slot is constant even below substitution. Tabulate it
before erasure so a symbolic vector use reduces at an arbitrary width. -/
def normalizeApplication {n k} : Ty n k → Ty n k
  | .named c ws as => .named c (Core.unaryArgs ws) (Core.unaryArgs as)
  | a => a

theorem normalizeApplication_eq {n k} (a : Ty n k) : normalizeApplication a = a := by
  cases a <;> simp only [normalizeApplication, Core.unaryArgs_eq]

def namedType (ns : Elaboration.Namespace) (ps : Params)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a})
    (p : Surface.Path) (ts : List Surface.Ty) : Check {a // TypeIn ns ps (.app p ts) a} :=
  match h : ns.typeBindingAt (components p) with
  | none => nominalType ns ps go p ts
  | some e => do
    -- The signature and binder environment keep binary products.
    -- An abbreviation cannot silently introduce an erased flat tuple.
    unless TupleShape.clear (e.body.erase (fun _ => 0)) ||
        e.grouping.any (fun k => decide (k.val.val = e.body)) do
      reject p.root.span "numeric type abbreviation requires tuple grouping"
    let ⟨args, hs⟩ ← typeArguments ns ps go ts
    if ok : Datatype.Source.Arg.Fits args e.params then
      let a := Datatype.Source.Arg.expand e args ok
      return ⟨normalizeApplication a, .binding h hs ok (by
        rw [normalizeApplication_eq]; exact Datatype.Source.Arg.expand_erase e args ok)⟩
    else reject p.root.span s!"wrong argument kinds or arity for {repr (components p)}"

def lowerTypeIn (ns : Elaboration.Namespace) (ps : Params) :
    Nat → (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a}
  | 0, t => reject t.span "type depth exhausted"
  | fuel+1, ⟨sp, t⟩ =>
    let go := lowerTypeIn ns ps fuel
    match t with
    | .app p [] =>
      if h : ns.typeAt (components p) = some bitHead then .ok ⟨.bit, .bit h⟩
      else if components p == ["bool"] || components p == ["nat"] then
        ordinaryTypeIn ns ps (fuel+1) ⟨sp, .app p []⟩
      else namedType ns ps go p []
    | .var x => ordinaryTypeIn ns ps (fuel+1) ⟨sp, .var x⟩
    | .app p [t] =>
      if h : components p = ["list"] then do
        let ⟨a, ha⟩ ← go t
        return ⟨.list a, .list h ha⟩
      else namedType ns ps go p [t]
    | .app p ts => namedType ns ps go p ts
    | .paren t => do
      let ⟨a, ha⟩ ← go t
      return ⟨a, .paren ha⟩
    | .tuple [t, u] => do
      let ⟨a, ha⟩ ← go t
      let ⟨b, hb⟩ ← go u
      return ⟨.prod a b, .prod ha hb⟩
    | .arrow t u => do
      let ⟨a, ha⟩ ← go t
      let ⟨b, hb⟩ ← go u
      return ⟨.arr a b, .arr ha hb⟩
    | _ => reject sp "unsupported type, kind or arity"

abbrev lowerType := lowerTypeIn initial

def SpecifiesIn (ns : Elaboration.Namespace) (s : Surface.Scheme) (sig : Signature) : Prop :=
  let q := s.quant.getD ⟨[], [], []⟩
  q.classes = [] ∧ sig.params = partition q.params ∧
    sig.params.types.Nodup ∧ sig.params.sizes.Nodup ∧
    RangesOf sig.params.sizes q.ranges sig.scheme.ranges ∧ TypeIn ns sig.params s.body.val sig.scheme.body

abbrev Specifies := SpecifiesIn initial

def signatureIn (ns : Elaboration.Namespace) (fuel : Nat) (s : Surface.Scheme) :
    Check {sig // SpecifiesIn ns s sig} :=
  let q := s.quant.getD ⟨[], [], []⟩
  let ps := partition q.params
  if h : q.classes = [] then
    if ok : ps.types.Nodup ∧ ps.sizes.Nodup then do
      let ⟨cs, hc⟩ ← ranges ps.sizes q.ranges
      let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel s.body
      return ⟨⟨ps, cs, a⟩, h, rfl, ok.1, ok.2, hc, ha⟩
    else reject s.body.span "duplicate quantified parameter"
  else reject s.body.span "class obligations require dictionary elaboration"

abbrev signature := signatureIn initial

end Silmaril.Logic.Lem.Numeric.Source
