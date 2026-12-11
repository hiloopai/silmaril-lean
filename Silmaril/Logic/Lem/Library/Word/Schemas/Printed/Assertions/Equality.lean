module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions.Defs
public import Silmaril.Logic.Lem.Library.Lists.Equality.Saved.Thms

/-! # Preserving the operands when a dictionary expands to a quantified equality -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
open Core Elaboration CrossTarget Observations
open Library.Lists.Equality (Structural)
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable (c : Linked.Certificate d) {a : Ty 0}

abbrev Saved := Library.Lists.Equality.Saved.Checked (world d)
def listMethod (l : Saved d) : Closed (world d).frag (Basic.cmpTy bits) :=
  .app (.global ⟨_, l.sym, fun _ => .bool⟩) (@Linked.cmpNat _ _ d _ _ c.exports .bool (inferInstanceAs (DecidableEq Bool))).term

private theorem lists {w : World} {D} (e : w.types = D) (l : Library.Lists.Equality.Saved.Checked w)
    (on : w.rules.isSome) (g : Closed w.frag (Basic.cmpTy .bool))
    (h : Structural (@Term.value _ D _ _ (w.runtimeAt e) g Fin.elim0)) :
    Structural (@Term.value _ D _ _ (w.runtimeAt e) (.app (.global ⟨_, l.sym, fun _ => .bool⟩) g) Fin.elim0) := by
  cases e
  exact l.structural on (fun _ => @Ty.denote _ w.types Fin.elim0 .bool) h

theorem structural (i : DecidableEq (val d a)) :
    Structural (eval d (@Linked.cmpNat _ _ d _ _ c.exports a i).term) := by
  rw [show eval d _ = _ from (@Linked.cmpNat _ _ d _ _ c.exports a i).law _]
  exact fun _ _ => @decide_eq_true_iff _ (i _ _)

theorem list_eq (l : Saved d) (i : DecidableEq (val d bits)) :
    eval d (listMethod d c l) = eval d (@Linked.cmpNat _ _ d _ _ c.exports bits i).term := by
  have h := lists (carriers d) l (Reduction.enabled d) _ (structural d c (a := .bool) (inferInstanceAs (DecidableEq Bool)))
  exact funext fun x => funext fun y => Bool.eq_iff_iff.mpr ((h x y).trans (structural d c i x y).symm)

abbrev Reduced (u : Closed (world d).frag a) := {z : Closed (world d).frag a // eval d z = eval d u}

/-- Compare the whole binary method, before applying it to either operand. -/
def comparator? (keys : List Key) (u : Closed (world d).frag (Basic.cmpTy a)) : Option (Reduced d u) := do
  let i ← dec? d c.shapes a
  let v := (@Linked.cmpNat _ _ d _ _ c.exports a i).term
  let deps := ["List", "listEqualBy"] :: keys
  if let some ⟨h⟩ := Reduction.matches? d deps v u then return ⟨v, h⟩
  if e : a = bits then
    let l ← Library.Lists.Equality.Saved.check? (world d)
    let ⟨h⟩ ← Reduction.matches? d deps (e.symm ▸ listMethod d c l) u
    return ⟨v, by cases e; exact (list_eq d c l i).symm.trans h⟩
  else none

def reduce (keys : List Key) (u : Closed (world d).frag a) : Reduced d u :=
  ⟨Reduction.reduced d keys u, Reduction.reduced_eq d keys u⟩

def reduceApp {b} {f : Closed (world d).frag (a.arr b)} {x : Closed (world d).frag a}
    (g : Reduced d f) (y : Reduced d x) : Reduced d (f.app x) :=
  ⟨g.val.app y.val, by
    change eval d g.val (eval d y.val) = eval d f (eval d x)
    rw [g.property, y.property]⟩

def equation? (keys : List Key) (u : Closed (world d).frag .bool) : Option (Reduced d u) := do
  let .app (a := a) .. := u | none
  let q ← Numbers.Emitted.operands? a u
  let op ← comparator? d c keys q.op
  let z := reduceApp d (reduceApp d op (reduce d keys q.lhs)) (reduce d keys q.rhs)
  return ⟨z.val, z.property.trans (congrArg (eval d) q.form.symm)⟩

/-- Reabstract the Boolean complement after the linked conditional has
consumed its argument. Accept only the two branches of negation. -/
def negation? (u : Closed (world d).frag .bool) : Option (Reduced d u) := do
  let p ← Numbers.Emitted.Arithmetic.if? d u
  let n := (Linked.complement d).term.app p.test
  let ⟨e⟩ ← Reduction.same (Directives.Linker.beta n) u
  have law : eval d (Directives.Linker.beta n) = eval d n := by
    let _ := D d; exact Directives.Linker.eval_beta (Observations.M d) Fin.elim0 _ n
  return ⟨n, law.symm.trans (congrArg (eval d) e)⟩

def normalized (keys : List Key) (u : Closed (world d).frag .bool) : Reduced d u :=
  let q := Directives.Linker.beta u
  match equation? d c keys q with
  | some x => ⟨x.val, x.property.trans (by
      let _ := D d; exact Directives.Linker.eval_beta (Observations.M d) Fin.elim0 _ u)⟩
  | none =>
    let z := reduce d keys u
    if let some v := negation? d z.val then ⟨v.val, v.property.trans z.property⟩ else z

end Silmaril.Logic.Lem.Library.Word.Schemas.Printed.Assertions
