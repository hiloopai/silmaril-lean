module

public import Silmaril.Logic.Lem.Elaboration.Shape.Annotation
public import Silmaril.Logic.Lem.Inference.Defs

/-! # Recovering anonymous ordinary type arguments on formal parameters -/

@[expose] public section
namespace Silmaril.Logic.Lem.Elaboration

/-- These indexed names cannot occur in source type annotations. -/
def inferredNames (n : Nat) : List String := (List.range n).map fun i => "#" ++ toString i

/-- Every parameter is distinct and recoverable from the exported type. -/
abbrev Signature.UsesParams (sig : Signature) : Prop :=
  sig.params.Nodup ∧
    ∀ i : Fin sig.scheme.arity, i.val ∈ (Inference.instantiate (n := 0) sig.scheme 0).vars

namespace Annotation

mutual

/-- Numeric variables are a separate kind of parameter. -/
def ty : Surface.TypeNode → List String
  | .var x => [x]
  | .wild | .length _ => []
  | .paren ⟨_, a⟩ => ty a
  | .arrow ⟨_, a⟩ ⟨_, b⟩ => ty a ++ ty b
  | .app _ ts | .backend _ ts | .tuple ts => types ts

def types : List Surface.Ty → List String
  | [] => []
  | ⟨_, t⟩ :: ts => ty t ++ types ts

end

end Annotation

namespace PartialDomain

mutual

/-- Replace each hole by a fresh ordinary parameter, in written order.
Preserve only explicitly listed variables. Formation checks that the
private parameters cannot capture them.
Recurse on type nodes so that even a declined proposal reduces in the
kernel without computing the size of a source variable. -/
def numberNodeWith (vs : List String) : Surface.TypeNode → StateT Nat Option Surface.TypeNode
  | .wild => fun i => some (.var ("#" ++ toString i), i + 1)
  | .app p ts => do return .app p (← numbersWith vs ts)
  | .paren ⟨s, t⟩ => do return .paren ⟨s, ← numberNodeWith vs t⟩
  | .arrow ⟨s, t⟩ ⟨r, u⟩ => do return .arrow ⟨s, ← numberNodeWith vs t⟩ ⟨r, ← numberNodeWith vs u⟩
  | .tuple ts => do return .tuple (← numbersWith vs ts)
  | .length x => pure (.length x)
  | .var x => if vs.contains x then pure (.var x) else fun _ => none
  | .backend .. => fun _ => none

def numbersWith (vs : List String) : List Surface.Ty → StateT Nat Option (List Surface.Ty)
  | [] => pure []
  | ⟨s, t⟩ :: ts => do return ⟨s, ← numberNodeWith vs t⟩ :: (← numbersWith vs ts)

end

def numberWith (vs : List String) (t : Surface.Ty) : StateT Nat Option Surface.Ty := do
  return ⟨t.span, ← numberNodeWith vs t.val⟩

abbrev numberNode := numberNodeWith []
abbrev numbers := numbersWith []
abbrev number := numberWith []

def hasHoles (t : Surface.Ty) : Bool := (number t 0).any (·.2 != 0)

/-- Lookup and alias specialization use the declaration's original namespace.
An alias that erases an anonymous argument leaves its type undetermined. -/
def FormsWith (ns : Namespace) (vs : List String) (t : Surface.Ty) (sig : Signature) : Prop :=
  sig.UsesParams ∧ ∃ u k, numberWith vs t 0 = some (u, k) ∧ k ≠ 0 ∧
    sig.params = vs ++ inferredNames k ∧ TypeIn ns sig.params u.val sig.result

def readWith (ns : Namespace) (vs : List String) (fuel : Nat) (t : Surface.Ty) :
    Option {sig // FormsWith ns vs t sig} :=
  match h : numberWith vs t 0 with
  | none => none
  | some (u, k) =>
    if nz : k ≠ 0 then do
      let ⟨a, ha⟩ ← (lowerTypeIn ns (vs ++ inferredNames k) fuel u).toOption
      let sig : Signature := ⟨vs ++ inferredNames k, a⟩
      if ok : sig.UsesParams then return ⟨sig, ok, u, k, h, nz, rfl, ha⟩ else none
    else none

abbrev Forms (ns : Namespace) := FormsWith ns []
abbrev read (ns : Namespace) := readWith ns []

/-- Demand an instance of the entire template and unambiguous source grouping. -/
def Fits (ns : Namespace) (t : Surface.Ty) {n} (a : Core.Ty n) : Prop :=
  TupleShape.clear a ∧ ∃ sig, Forms ns t sig ∧ ∃ σ, sig.result.subst σ = a

def check (ns : Namespace) (fuel : Nat) (t : Surface.Ty) {n} (a : Core.Ty n) :
    Option (PLift (Fits ns t a)) := do
  if clear : TupleShape.clear a then
    let ⟨sig, formed⟩ ← read ns fuel t
    let ⟨σ, eq⟩ ← (arguments sig.scheme a t.span).toOption
    return ⟨clear, sig, formed, σ, eq⟩
  else none

/-- Only the names actually written in this domain precede the holes.
They can occur in a different order from the surrounding signature. -/
def written (t : Surface.Ty) := (Annotation.ty t.val).eraseDups

structure Template (ns : Namespace) (ps : List String) (t : Surface.Ty) where
  sig : Signature
  formed : FormsWith ns (written t) t sig
  bound : ∀ i : Fin sig.params.length, i.val < (written t).length →
    (ps.finIdxOf? (sig.params.get i)).isSome

def template? (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) :
    Option (Template ns ps t) := do
  let ⟨sig, h⟩ ← readWith ns (written t) fuel t
  if ok : ∀ i : Fin sig.params.length, i.val < (written t).length →
      (ps.finIdxOf? (sig.params.get i)).isSome then return ⟨sig, h, ok⟩ else none

namespace Template
variable {ns : Namespace} {ps : List String} {t : Surface.Ty} (u : Template ns ps t)

def holes := u.sig.params.length - (written t).length

def rigid (i : Fin u.sig.params.length) (h : i.val < (written t).length) : Fin ps.length :=
  (ps.finIdxOf? (u.sig.params.get i)).get (u.bound i h)

/-- Match every written variable by name. Never look up the private
suffix in the ambient scope, even when it too has generalized slots. -/
abbrev Fixed (σ : Fin u.sig.params.length → Core.Ty ps.length) : Prop :=
  ∀ i, if h : i.val < (written t).length then σ i = .param (u.rigid i h) else True

def pattern (start : Nat) : Inference.Pattern ps.length :=
  Inference.Pattern.encode (fun i =>
    if h : i.val < (written t).length then Inference.Pattern.rigid (u.rigid i h)
    else .var (start + (i.val - (written t).length))) u.sig.result

end Template

/-- The entire instance fixes written names and determines every hole. -/
def Instance (ns : Namespace) (ps : List String) (t : Surface.Ty) (a : Core.Ty ps.length) : Prop :=
  ∃ u : Template ns ps t, ∃ σ, u.Fixed σ ∧ u.sig.result.subst σ = a

def Template.instance? {ns ps t} (u : Template ns ps t) (a : Core.Ty ps.length) :
    Option (PLift (Instance ns ps t a)) := do
  let ⟨σ, eq⟩ ← (arguments u.sig.scheme a t.span).toOption
  if fixed : u.Fixed σ then return ⟨u, σ, fixed, eq⟩ else none

/-- The carrier-only check remains available to clients without source keys. -/
def FitsIn (ns : Namespace) (ps : List String) (t : Surface.Ty) (a : Core.Ty ps.length) : Prop :=
  TupleShape.clear a ∧ Instance ns ps t a

def Template.check {ns ps t} (u : Template ns ps t) (a : Core.Ty ps.length) :
    Option (PLift (FitsIn ns ps t a)) :=
  if h : TupleShape.clear a then (u.instance? a).map fun e => ⟨h, e.down⟩ else none

def checkIn (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) (a : Core.Ty ps.length) :
    Option (PLift (FitsIn ns ps t a)) :=
  (template? ns ps fuel t).bind (·.check a)

/-- The type and grouping judgments refer to the same source and carrier. -/
def AtKey (ns : Namespace) (ps : List String) (t : Surface.Ty) (k : Core.Ty ps.length) : Prop :=
  Shape.Boundaries ns ps t.val k ∧ Instance ns ps t (TupleShape.lower k)

def Template.key? {ns ps t} (u : Template ns ps t) (fuel : Nat) (a : Core.Ty ps.length) :
    Option {k : TupleShape.Key a // AtKey ns ps t k.val} := do
  let h ← u.instance? a
  let ⟨k, layout⟩ ← Shape.boundaries? ns ps fuel t a
  return ⟨k, layout, k.property.2.symm ▸ h.down⟩

end PartialDomain

/-- Erased formation retains a witness of the original annotation's grouping. -/
abbrev Annotation.Fits (ns : Namespace) (ps : List String) (t : Surface.Ty) (a : Core.Ty ps.length) : Prop :=
  TypeIn ns ps t.val a ∨ ∃ k : TupleShape.Key a, PartialDomain.AtKey ns ps t k.val

def Annotation.check (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) (a : Core.Ty ps.length) :
    Option (PLift (Fits ns ps t a)) :=
  match lowerTypeIn ns ps fuel t with
  | .ok ⟨b, hb⟩ => if eq : b = a then some ⟨.inl (eq ▸ hb)⟩ else none
  | .error _ => do
    let u ← PartialDomain.template? ns ps fuel t
    let k ← u.key? fuel a
    return ⟨.inr ⟨k.val, k.property⟩⟩

abbrev Shape.AscribedType (ns : Namespace) (ps : List String) (t : Surface.Ty) (k : Core.Ty ps.length) :=
  Shape.TypeOf ns ps t.val k ∨ PartialDomain.AtKey ns ps t k

def Shape.ascribedKey? (ns : Namespace) (ps : List String) (fuel : Nat) (t : Surface.Ty) (a : Core.Ty ps.length) :
    Option {k : TupleShape.Key a // AscribedType ns ps t k.val} :=
  (annotation ns ps fuel t a).map (fun k => ⟨k.val, .inl k.property⟩) <|> do
    let u ← PartialDomain.template? ns ps fuel t
    let k ← u.key? fuel a
    return ⟨k.val, .inr k.property⟩

end Silmaril.Logic.Lem.Elaboration
