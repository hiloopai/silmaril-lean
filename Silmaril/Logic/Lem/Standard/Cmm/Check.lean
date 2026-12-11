module

public import Silmaril.Logic.Lem.Standard.Cmm.Templates
public import Silmaril.Logic.Lem.Recursion.Ranked.Inspect

/-! # Check the original Cmm and Relation equations in one world -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Cmm
open Core Elaboration Directives Directives.Cmm
open Library.Collections.Client
open Library.Lists.Inline.Check (Symbol resolve matchBody)

variable (w : World)

/-- Keep the named collection imports. Other expansions require an original
saved body and the matching symbol identity at its whole scheme. -/
def unfoldImports : Inline.Rules w.frag := fun s c =>
  match w.observe s c with
  | .definition k => if [Library.Collections.Op.member, .union, .subset, .finite].any (·.slot.key == k) then none
      else Recursion.Ranked.savedRules w s c
  | _ => none

theorem unfold_agrees : @Inline.Rules.Agrees w.frag w.types (unfoldImports w) w.runtime := by
  intro s c b h
  unfold unfoldImports at h
  split at h <;> first | contradiction | (split at h <;> first | contradiction | exact Recursion.Ranked.saved_agrees w s c b h)

def expand {s : Scheme} : Nat → Body w.frag s → Body w.frag s
  | 0, b => b
  | n+1, b => Inline.expand (unfoldImports w).templates (expand n b)

theorem expand_value {s : Scheme} (n) (b : Body w.frag s) :
    @Term.value _ w.types _ _ w.runtime (expand w n b) = @Term.value _ w.types _ _ w.runtime b := by
  induction n with
  | zero => rfl
  | succ n ih => exact (funext fun δ => Inline.eval_rules w.runtime δ _ (unfold_agrees w) (expand w n b) _).trans ih

variable {w}

def checkExpanded {k : Key} {a : Ty 1} (x : Symbol w k a) (b : Term w.frag Fin.elim0 a) :
    Option (PLift (@Term.value _ w.types _ _ w.runtime b = x.value)) := do
  let ⟨s, c, h, t, e⟩ ← w.bodyAt k
  let old : SavedBody w.runtime w.lookup k :=
    ⟨s, c, h, expand w 5 t, fun δ => (e δ).trans (congrFun (expand_value w 5 t).symm δ)⟩
  let ⟨same⟩ ← matchBody w.symbolEq x.found (expand w 3 (s := ⟨1, a⟩) b) old
  return ⟨(expand_value w 3 (s := ⟨1, a⟩) b).symm.trans same⟩

structure Certified (w : World) where
  inputs : Inputs w.frame
  sets : Sets w
  names : Names w
  over_eq : @Term.value _ w.types _ _ w.runtime (overBody inputs sets) = names.relOver.value
  total_eq : @Term.value _ w.types _ _ w.runtime (totalBody inputs sets) = names.total.value
  flip_eq : @Term.value _ w.types _ _ w.runtime names.flip = names.relation.value
  order_eq : @Term.value _ w.types _ _ w.runtime (names.combine inputs) = names.order.value

/-- Bind the two wrapper calls to the actual preceding canonical keys
before checking the full predicates. Never evaluate a quantifier. -/
def certify (i : Inputs w.frame) : Except String (Certified w) := do
  let some z := resolve w key orderType | throw "missing Cmm.strict_total_order_over"
  let some a := resolve w ["Cmm", "relation_over"] (Ty.bool.arr sourceType) | throw "missing Cmm.relation_over"
  let some b := resolve w ["Relation", "relOver"] overType | throw "missing Relation.relOver"
  let some c := resolve w ["Relation", "isTotalOrderOn"] totalType | throw "missing Relation.isTotalOrderOn"
  let x : Names w := ⟨b, a, c, z⟩
  let some ⟨hz⟩ := z.check w.symbolEq (x.combine i) | throw "unexpected Cmm.strict_total_order_over body"
  let some ⟨ha⟩ := a.check w.symbolEq x.flip | throw "unexpected Cmm.relation_over body"
  let some sub := Schemas.symbol? w .subset | throw "missing Set.isSubsetOf"
  let some union := Schemas.symbol? w .union | throw "missing Set.union"
  let some mem := Schemas.symbol? w .member | throw "missing Set.IN"
  let u : Sets w := ⟨sub, union, mem⟩
  let some ⟨hb⟩ := checkExpanded b (overBody i u) | throw "unexpected Relation.relOver body"
  let some ⟨hc⟩ := checkExpanded c (totalBody i u) | throw "unexpected Relation.isTotalOrderOn body"
  return ⟨i, u, x, hb, hc, ha, hz⟩

end Silmaril.Logic.Lem.Standard.Cmm
