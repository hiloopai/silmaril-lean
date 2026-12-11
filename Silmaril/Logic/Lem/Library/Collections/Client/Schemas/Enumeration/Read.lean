module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration.Defs

/-! # Read closed scalar values and selected methods by saved-body reduction -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
open Core Elaboration Literals Equations
variable {w : World} {a : Ty 0} (on : w.rules.isSome)

/-- Only follow definitions and projections with a proof of agreement.
A failed or exhausted search gives no conclusion. -/
def through? {P : @Val 0 w.types Fin.elim0 a → Prop}
    (test : (x : Closed w a) → Option (PLift (P (value x)))) :
    Nat → (x : Closed w a) → Option (PLift (P (value x)))
  | 0, x => test x
  | fuel+1, x => test x <|> do
    let u := Recursion.Ranked.field w on x
    let ⟨h⟩ ← through? test fuel u.val
    return ⟨(congrArg P u.property).mp h⟩

def sameValue? (x y : Closed w a) : Option (PLift (value x = value y)) := do
  let ⟨ok⟩ ← Directives.Linker.compareBodiesWith w.symbolEq (s := ⟨0,a⟩) x y
  return ⟨congrFun (ok w.types w.runtime) Fin.elim0⟩

variable {t r fs} (p : Standard.Prepared t) (b : DevelopmentWith r p.types fs)

def scalars (part : Component p.rules r p.types) :
    Adapter.Imports p.types b.world (b.files.extension.types_eq.trans p.scalars.eq_types.symm) :=
  let i := p.scalarPart (p.expressionPart.trans part)
  let basis := p.scalars.eq_types.symm ▸ i.primitives
  includeThrough (b.world.includes b.files.extension.rules_eq _) (includeThrough basis (Adapter.ownBasis t p.types))

variable {base : TypeModel} {hd : w.types = Scalar.types base} (i : Adapter.Imports base w hd)

private theorem value_at {D : TypeModel} (e : w.types = D) (x : Closed w a) :
    HEq (value x) (@Term.value _ D _ _ (w.runtimeAt e) x Fin.elim0) := by cases e; rfl

theorem scalar_value (x : Term Scalar.fragment Fin.elim0 a) :
    letI := Scalar.types base
    HEq (value (x.map i.scalar.hom)) (@Term.value _ (Scalar.types base) _ _ (Scalar.model base) x Fin.elim0) :=
  letI := Scalar.types base
  (value_at hd _).trans (heq_of_eq (i.scalar.eval Fin.elim0 x _))

def order? (c : Scalar.Comparison) (x : Closed w (Basic.cmpTy .nat)) :
    Option (PLift (value x = c.eval (α := Nat))) :=
  letI := Scalar.types base
  let term := (Scalar.External.comparison .nat c).term
  through? (a := Basic.cmpTy .nat) on (P := fun f => f = c.eval (α := Nat)) (fun u => do
    let ⟨e⟩ ← sameValue? u (term.map i.scalar.hom)
    return ⟨e.trans (eq_of_heq (scalar_value i term))⟩) 5 x

/-- Payloads are proposals. Both the selected conversion and the payload
must reduce to the specified scalar basis symbols. -/
def number? (hints : List Nat) (x : Closed w .nat) : Option {n : Nat // value x = n} :=
  letI := Scalar.types base
  do
    let .app method arg := x.erase | none
    let f ← method.check Fin.elim0 (Scalar.numeral.arr .nat)
    let v ← arg.check Fin.elim0 Scalar.numeral
    let ⟨e⟩ ← sameValue? x (.app f v)
    let m := Recursion.Ranked.field w on f
    let m' := Recursion.Ranked.field w on m.val
    have step : value x = value (.app m'.val v) :=
      e.trans (congrFun (m'.property.trans m.property).symm (value v))
    hints.findSome? fun n => do
      let term := Term.app (Scalar.External.fromNumeral .nat).term (Scalar.payload n)
      let ⟨ok⟩ ← sameValue? (.app m'.val v) (term.map i.scalar.hom)
      return ⟨n, step.trans (ok.trans (eq_of_heq (scalar_value i term)))⟩

def numbers? (hints : List Nat) : (xs : Items w) → Option {ns : List Nat // numbers xs = ns}
  | [] => some ⟨[], rfl⟩
  | x :: xs => do
    let a ← number? on i hints x
    let b ← numbers? hints xs
    return ⟨a.val :: b.val, congrArg₂ List.cons a.property b.property⟩

def listTest (v : Lists.Equality.Saved.Checked w) (eq : Closed w (Basic.cmpTy .nat)) :
    Closed w (Basic.cmpTy (.list .nat)) :=
  .app (.global ⟨_, v.sym, fun _ => .nat⟩) eq

def listEquality? (op : Closed w (Basic.cmpTy (.list .nat))) :
    Option (PLift (Recursion.Ranked.Equality w op)) := do
  let v ← Lists.Equality.Saved.check? w
  through? (a := Basic.cmpTy (.list .nat)) on (P := fun f => Lists.Equality.Structural f) (fun u => do
    let .app _ x := u.erase | none
    let eq ← x.check Fin.elim0 (Basic.cmpTy .nat)
    let ⟨same⟩ ← sameValue? u (listTest v eq)
    let ⟨law⟩ ← Recursion.Ranked.equality w on 6 eq
    return ⟨(congrArg Lists.Equality.Structural same).mpr (v.structural on nums law)⟩) 4 op

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Enumeration
