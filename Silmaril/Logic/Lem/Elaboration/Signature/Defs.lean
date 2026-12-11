module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Explicit signatures and rigid type instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

/-- The ordinary checker has rigid type parameters and no free lengths. -/
abbrev rigidProfile (ps : List String) : Datatype.Source.Profile := ⟨ps.map (fun _ => .ty), ps, []⟩

def sizeArg : Surface.TypeNode → Option Surface.Length
  | .length x => some x
  | .paren x => sizeArg x.val
  | _ => none

/-- The declarative specialization substitutes evaluated lengths first,
then instantiates the resulting Core scheme. -/
def bindingType {ps} (e : Datatype.Source.Entry) (args : List (Datatype.Source.Arg (rigidProfile ps)))
    (ok : Datatype.Source.Arg.Fits args e.params) : Ty ps.length :=
  (e.body.erase (fun i => ((Datatype.Source.Arg.lengths args).get (i.cast ok.lengths.symm)).eval Fin.elim0)).subst
    (fun i => ((Datatype.Source.Arg.types args).get (i.cast ok.types.symm)).erase Fin.elim0)

/-- The predefined spelling denotes Core naturals only in the absence
of a visible type declaration. Qualified names use ordinary lookup. -/
def BuiltinNat (ns : Namespace) (p : Surface.Path) : Prop :=
  components p = ["nat"] ∧ ns.typeBindingAt ["nat"] = none ∧ ns.typeAt ["nat"] = none

instance (ns : Namespace) (p : Surface.Path) : Decidable (BuiltinNat ns p) := by
  unfold BuiltinNat; infer_instance

mutual
/-- Type formation in the visible Lem type namespace. Variables are rigid. -/
inductive TypeIn (ns : Namespace) (ps : List String) : Surface.TypeNode → Ty ps.length → Prop where
  | var (i : Fin ps.length) : TypeIn ns ps (.var (ps.get i)) (.param i)
  | bool {p} : components p = ["bool"] → TypeIn ns ps (.app p []) .bool
  | nat {p} : BuiltinNat ns p → TypeIn ns ps (.app p []) .nat
  | list {p t a} : components p = ["list"] → TypeIn ns ps t.val a →
      TypeIn ns ps (.app p [t]) (.list a)
  | prod {t u a b} : TypeIn ns ps t.val a → TypeIn ns ps u.val b →
      TypeIn ns ps (.tuple [t, u]) (.prod a b)
  | tuple {t u v ts a b} : TypeIn ns ps t.val a → TypeIn ns ps (.tuple (u :: v :: ts)) b →
      TypeIn ns ps (.tuple (t :: u :: v :: ts)) (.prod a b)
  | arr {t u a b} : TypeIn ns ps t.val a → TypeIn ns ps u.val b →
      TypeIn ns ps (.arrow t u) (.arr a b)
  | paren {t a} : TypeIn ns ps t.val a → TypeIn ns ps (.paren t) a

  | named {p ts c sizes args} : ns.typeAt (components p) = some c →
      c.numArity = 0 → (h : c.arity = ts.length) →
      (∀ i, TypeIn ns ps (ts.get (i.cast h)).val (args i)) →
      TypeIn ns ps (.app p ts) (.named c sizes args)

  | binding {p ts e args} : ns.typeBindingAt (components p) = some e → TypeArgs ns ps ts args →
      (ok : Datatype.Source.Arg.Fits args e.params) →
      TypeIn ns ps (.app p ts) (bindingType e args ok)

/-- Keep the interleaving of numeric and ordinary arguments until the
entry's declared profile is checked. -/
inductive TypeArgs (ns : Namespace) (ps : List String) :
    List Surface.Ty → List (Datatype.Source.Arg (rigidProfile ps)) → Prop where
  | nil : TypeArgs ns ps [] []
  | ty {t a ts args} : TypeIn ns ps t.val a → TypeArgs ns ps ts args →
      TypeArgs ns ps (t :: ts) (.ty (Numeric.Ty.ofCore .param a) :: args)
  | size {t x n ts args} : sizeArg t.val = some x → Numeric.Source.LengthOf [] x.val n →
      TypeArgs ns ps ts args → TypeArgs ns ps (t :: ts) (.length n :: args)
end

abbrev TypeOf := TypeIn (.mk [] [] [])

/-- Traverse a dependent, finite collection in source order. -/
def gather : {k : Nat} → {α : Fin k → Type} →
    ((i : Fin k) → Check (α i)) → Check ((i : Fin k) → α i)
  | 0, _, _ => .ok fun i => i.elim0
  | _+1, _, f => do
    let a ← f 0
    let rest ← gather fun i => f i.succ
    return Fin.cases a rest

def nominalType (ns : Namespace) (ps : List String)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a})
    (p : Surface.Path) (ts : List Surface.Ty) :
    Check {a // TypeIn ns ps (.app p ts) a} :=
  match found : ns.typeAt (components p) with
  | none => reject p.root.span s!"unknown type {repr (components p)}"
  | some c =>
    if numeric : c.numArity = 0 then
      if arity : c.arity = ts.length then do
        let sizes := fun (i : Fin c.numArity) => (i.cast numeric).elim0 (α := Nat)
        -- Match Scalar.atom definitionally so checked signatures reduce during kernel replay.
        if empty : c.arity = 0 then
          return ⟨.named c sizes (fun _ => .bool),
            .named found numeric arity (fun i => (i.cast empty).elim0)⟩
        let xs ← gather fun (i : Fin c.arity) => go (ts.get (i.cast arity))
        let args := fun i => (xs i).1
        return ⟨.named c sizes (Core.nominalArgs .bool args), by
          rw [Core.nominalArgs_eq]
          exact .named found numeric arity (fun i => (xs i).2)⟩
      else reject p.root.span "type constructor arity mismatch"
    else reject p.root.span "unsupported numeric type argument"

def typeArguments (ns : Namespace) (ps : List String)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a}) :
    (ts : List Surface.Ty) → Check {args // TypeArgs ns ps ts args}
  | [] => .ok ⟨[], .nil⟩
  | t :: ts =>
    match h : sizeArg t.val with
    | some x => do
      let ⟨n, hn⟩ ← Numeric.Source.length [] x
      let ⟨args, hs⟩ ← typeArguments ns ps go ts
      return ⟨.length n :: args, .size h hn hs⟩
    | none => do
      let ⟨a, ha⟩ ← go t
      let ⟨args, hs⟩ ← typeArguments ns ps go ts
      return ⟨.ty (Numeric.Ty.ofCore .param a) :: args, .ty ha hs⟩

def namedType (ns : Namespace) (ps : List String)
    (go : (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a})
    (p : Surface.Path) (ts : List Surface.Ty) :
    Check {a // TypeIn ns ps (.app p ts) a} :=
  match found : ns.typeBindingAt (components p) with
  | none => nominalType ns ps go p ts
  | some e => do
    let ⟨args, hs⟩ ← typeArguments ns ps go ts
    if ok : Datatype.Source.Arg.Fits args e.params then
      -- Instantiate the erased body. This tabulates the resulting type
      -- arguments even when the syntax uses a reordered profile or alias.
      let ws := Datatype.Template.lengthArgs (Datatype.Source.Arg.lengths args)
      let as := Datatype.Template.arguments (Datatype.Source.Arg.types args)
      let a := (e.body.erase fun i => (ws (i.cast ok.lengths.symm)).eval Fin.elim0).subst
        (fun i => (as (i.cast ok.types.symm)).erase Fin.elim0)
      have eq : a = bindingType e args ok := by
        simp only [a, ws, as, Datatype.Template.lengthArgs_eq, Datatype.Template.arguments_eq, bindingType]
      return ⟨a, eq.symm ▸ TypeIn.binding found hs ok⟩
    else reject p.root.span s!"wrong argument kinds or arity for {repr (components p)}"

def lowerTypeIn (ns : Namespace) (ps : List String) :
    Nat → (t : Surface.Ty) → Check {a // TypeIn ns ps t.val a}
  | 0, t => reject t.span "type depth exhausted"
  | k+1, ⟨span, t⟩ =>
    match t with
    | .var x =>
      if h : ps.idxOf x < ps.length then
        let i : Fin ps.length := ⟨ps.idxOf x, h⟩
        have e : ps.get i = x := List.getElem_idxOf h
        .ok ⟨.param i, e ▸ TypeIn.var i⟩
      else reject span s!"unbound type variable '{x}"
    | .app p [] =>
      if h : components p = ["bool"] then .ok ⟨.bool, .bool h⟩
      else if h : BuiltinNat ns p then .ok ⟨.nat, .nat h⟩
      else namedType ns ps (lowerTypeIn ns ps k) p []
    | .app p [t] =>
      if h : components p = ["list"] then do
        let ⟨a, ha⟩ ← lowerTypeIn ns ps k t
        return ⟨.list a, .list h ha⟩
      else namedType ns ps (lowerTypeIn ns ps k) p [t]
    | .app p ts => namedType ns ps (lowerTypeIn ns ps k) p ts
    | .paren t => do
      let ⟨a, h⟩ ← lowerTypeIn ns ps k t
      return ⟨a, .paren h⟩
    | .tuple [t, u] => do
      let ⟨a, h⟩ ← lowerTypeIn ns ps k t
      let ⟨b, g⟩ ← lowerTypeIn ns ps k u
      return ⟨.prod a b, .prod h g⟩
    | .tuple (t :: u :: v :: ts) => do
      let ⟨a, h⟩ ← lowerTypeIn ns ps k t
      let ⟨b, g⟩ ← lowerTypeIn ns ps k ⟨span, .tuple (u :: v :: ts)⟩
      return ⟨.prod a b, .tuple h g⟩
    | .arrow t u => do
      let ⟨a, h⟩ ← lowerTypeIn ns ps k t
      let ⟨b, g⟩ ← lowerTypeIn ns ps k u
      return ⟨.arr a b, .arr h g⟩
    | _ => reject span "unsupported type or type constructor arity"

abbrev lowerType := lowerTypeIn (.mk [] [] [])

def parameters : Option Surface.Quantification → Option (List String)
  | none => some []
  | some ⟨ps, [], []⟩ => ps.mapM fun p =>
    match p with | .ty x => some x.val | .length _ => none
  | _ => none

def SpecifiesIn (ns : Namespace) (s : Surface.Scheme) (sig : Signature) : Prop :=
  parameters s.quant = some sig.params ∧ sig.params.Nodup ∧
    TypeIn ns sig.params s.body.val sig.result

abbrev Specifies := SpecifiesIn (.mk [] [] [])

def signatureIn (ns : Namespace) (fuel : Nat) (s : Surface.Scheme) : Check {sig // SpecifiesIn ns s sig} :=
  match h : parameters s.quant with
  | none => reject s.body.span "unsupported constrained or length-polymorphic signature"
  | some ps =>
    if nodup : ps.Nodup then do
      let ⟨a, ha⟩ ← lowerTypeIn ns ps fuel s.body
      return ⟨⟨ps, a⟩, h, nodup, ha⟩
    else reject s.body.span "duplicate quantified type parameter"

abbrev signature := signatureIn (.mk [] [] [])

variable {m n : Nat}

/-- Read a proposed argument from the first matching position of a complete
instance. Substitution into the *entire* scheme checks repeated occurrences. -/
def argumentAt (i : Fin m) : Ty m → Ty n → Option (Ty n)
  | .param j, a => if i = j then some a else none
  | .list t, .list a => argumentAt i t a
  | .prod t u, .prod a b | .arr t u, .arr a b =>
    argumentAt i t a <|> argumentAt i u b
  | .named c _ ts, .named d _ us =>
    if h : c.arity = d.arity then
      (List.finRange c.arity).findSome? fun j => argumentAt i (ts j) (us (j.cast h))
    else none
  | _, _ => none

/-- Empty and singleton instantiations reduce under a nominal type binder. -/
def rigidArgs (σ : Fin m → Ty n) : Fin m → Ty n :=
  Core.nominalArgs .bool σ

theorem rigidArgs_eq (σ : Fin m → Ty n) : rigidArgs σ = σ := Core.nominalArgs_eq _ σ

def arguments (s : Scheme) (a : Ty n) (span : Surface.Span) :
    Check {σ : Fin s.arity → Ty n // s.body.subst σ = a} :=
  let pick := fun i => argumentAt i s.body a
  if h : ∀ i, (pick i).isSome then
    let σ := rigidArgs fun i => (pick i).get (h i)
    if ok : s.body.subst σ = a then .ok ⟨σ, ok⟩
    else reject span "inconsistent type instance"
  else reject span "type instance does not determine every parameter"

end Silmaril.Logic.Lem.Elaboration
