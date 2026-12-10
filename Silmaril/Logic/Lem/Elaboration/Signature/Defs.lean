module

public import Silmaril.Logic.Lem.Elaboration.World.Defs

/-! # Explicit signatures and rigid type instances -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration
open Core

abbrev Check := Except Surface.Diagnostic

def reject {α : Type _} (s : Surface.Span) (msg : String) : Check α :=
  .error ⟨s, msg⟩

/-- Type formation in the initial Lem type namespace. Variables are rigid. -/
inductive TypeOf (ps : List String) : Surface.TypeNode → Ty ps.length → Prop where
  | var (i : Fin ps.length) : TypeOf ps (.var (ps.get i)) (.param i)
  | bool {p} : components p = ["bool"] → TypeOf ps (.app p []) .bool
  | nat {p} : components p = ["nat"] → TypeOf ps (.app p []) .nat
  | list {p t a} : components p = ["list"] → TypeOf ps t.val a →
      TypeOf ps (.app p [t]) (.list a)
  | prod {t u a b} : TypeOf ps t.val a → TypeOf ps u.val b →
      TypeOf ps (.tuple [t, u]) (.prod a b)
  | arr {t u a b} : TypeOf ps t.val a → TypeOf ps u.val b →
      TypeOf ps (.arrow t u) (.arr a b)
  | paren {t a} : TypeOf ps t.val a → TypeOf ps (.paren t) a

def lowerType (ps : List String) :
    Nat → (t : Surface.Ty) → Check {a // TypeOf ps t.val a}
  | 0, t => reject t.span "type depth exhausted"
  | k+1, ⟨span, t⟩ =>
    match t with
    | .var x =>
      if h : ps.idxOf x < ps.length then
        let i : Fin ps.length := ⟨ps.idxOf x, h⟩
        have e : ps.get i = x := List.getElem_idxOf h
        .ok ⟨.param i, e ▸ TypeOf.var i⟩
      else reject span s!"unbound type variable '{x}"
    | .app p [] =>
      if h : components p = ["bool"] then .ok ⟨.bool, .bool h⟩
      else if h : components p = ["nat"] then .ok ⟨.nat, .nat h⟩
      else reject span s!"unknown nullary type {repr (components p)}"
    | .app p [t] =>
      if h : components p = ["list"] then do
        let ⟨a, ha⟩ ← lowerType ps k t
        return ⟨.list a, .list h ha⟩
      else reject span s!"unknown unary type {repr (components p)}"
    | .paren t => do
      let ⟨a, h⟩ ← lowerType ps k t
      return ⟨a, .paren h⟩
    | .tuple [t, u] => do
      let ⟨a, h⟩ ← lowerType ps k t
      let ⟨b, g⟩ ← lowerType ps k u
      return ⟨.prod a b, .prod h g⟩
    | .arrow t u => do
      let ⟨a, h⟩ ← lowerType ps k t
      let ⟨b, g⟩ ← lowerType ps k u
      return ⟨.arr a b, .arr h g⟩
    | _ => reject span "unsupported type or type constructor arity"

structure Signature where
  params : List String
  result : Ty params.length

abbrev Signature.scheme (sig : Signature) : Scheme := ⟨sig.params.length, sig.result⟩

def parameters : Option Surface.Quantification → Option (List String)
  | none => some []
  | some ⟨ps, [], []⟩ => ps.mapM fun p =>
    match p with | .ty x => some x.val | .length _ => none
  | _ => none

def Specifies (s : Surface.Scheme) (sig : Signature) : Prop :=
  parameters s.quant = some sig.params ∧ sig.params.Nodup ∧
    TypeOf sig.params s.body.val sig.result

def signature (fuel : Nat) (s : Surface.Scheme) : Check {sig // Specifies s sig} :=
  match h : parameters s.quant with
  | none => reject s.body.span "unsupported constrained or length-polymorphic signature"
  | some ps =>
    if nodup : ps.Nodup then do
      let ⟨a, ha⟩ ← lowerType ps fuel s.body
      return ⟨⟨ps, a⟩, h, nodup, ha⟩
    else reject s.body.span "duplicate quantified type parameter"

variable {m n : Nat}

/-- Read a proposed argument from the first matching position of a complete
instance. Substitution into the *entire* scheme checks repeated occurrences. -/
def argumentAt (i : Fin m) : Ty m → Ty n → Option (Ty n)
  | .param j, a => if i = j then some a else none
  | .list t, .list a => argumentAt i t a
  | .prod t u, .prod a b | .arr t u, .arr a b =>
    argumentAt i t a <|> argumentAt i u b
  | _, _ => none

def arguments (s : Scheme) (a : Ty n) (span : Surface.Span) :
    Check {σ : Fin s.arity → Ty n // s.body.subst σ = a} :=
  let pick := fun i => argumentAt i s.body a
  if h : ∀ i, (pick i).isSome then
    let σ := fun i => (pick i).get (h i)
    if ok : s.body.subst σ = a then .ok ⟨σ, ok⟩
    else reject span "inconsistent type instance"
  else reject span "type instance does not determine every parameter"

end Silmaril.Logic.Lem.Elaboration
