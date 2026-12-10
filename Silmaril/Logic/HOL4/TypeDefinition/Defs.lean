module

public import Silmaril.Logic.HOL4.TypeDefinition.Old.Thms
public import Silmaril.Logic.HOL4.Notation

@[expose] public section

/-! # Ground HOL4 type definitions and their named bijections

The ambient arity table reserves a slot. All parent schemes and the
closed predicate must be in the old language. Admission also requires
nonemptiness in the parent theory. -/

namespace Silmaril.Logic.HOL4

open Institution

variable {O : TypeOps} {S : Signature O}

structure TypeDefinition (S : Signature O) where
  key : QName
  slot : O key = some 0
  external : key.thy ≠ "min"
  old : ∀ r s, S.lookup r = some s → s.type.avoids key
  base : Ty O 0
  pred : Term S [] (.arr base .bool)
  prior : pred.avoids key
  rep : FreshName S
  abs : FreshName S
  theory : rep.key.thy = key.thy ∧ abs.key.thy = key.thy
  distinct : abs.key ≠ rep.key

namespace TypeDefinition

def check (key : QName) (old : ∀ r s, S.lookup r = some s → s.type.avoids key)
    {base : Ty O 0} (pred : Term S [] (.arr base .bool))
    (rep abs : String) : Option (TypeDefinition S) :=
  let r := QName.mk key.thy rep
  let a := QName.mk key.thy abs
  if h : O key = some 0 ∧ key.thy ≠ "min" ∧ pred.avoids key ∧ a ≠ r then
    if hr : r.external ∧ S.lookup r = none then
      if ha : a.external ∧ S.lookup a = none then
        some ⟨key, h.1, h.2.1, old, base, pred, h.2.2.1,
          ⟨r, hr.1, hr.2⟩, ⟨a, ha.1, ha.2⟩, ⟨rfl, rfl⟩, h.2.2.2⟩
      else none
    else none
  else none

variable (d : TypeDefinition S)

def ty : Ty O 0 := .op d.key 0 d.slot d.external
def repTy : Ty O 0 := .arr d.ty d.base
def absTy : Ty O 0 := .arr d.base d.ty

def second : FreshName (d.rep.declare (.ground d.repTy)) :=
  ⟨d.abs.key, d.abs.external, by simp [FreshName.declare, d.distinct, d.abs.fresh]⟩

def target := d.second.declare (.ground d.absTy)

theorem inclusion : S ≤ d.target :=
  le_trans (d.rep.inclusion _) (d.second.inclusion _)

def repr : Term d.target [] d.repTy := (d.rep.ref d.repTy).map (d.second.inclusion _)
def abstr : Term d.target [] d.absTy := d.second.ref d.absTy

/-- ABS after REP is the identity. -/
def inverse : Sentence d.target :=
  let compose : Term d.target [] (.arr d.absTy (.arr d.repTy (.arr d.ty d.ty))) :=
    hol4%[fun a r x => a (r x)]
  .eq ((compose.app d.abstr).app d.repr) hol4%[fun x => x]

/-- The fixed points of REP after ABS are precisely the defining subset. -/
def rangeEq : Sentence d.target :=
  let fixed : Term d.target [] (.arr d.absTy (.arr d.repTy (.arr d.base .bool))) :=
    hol4%[fun a r y => r (a y) = y]
  .eq ((fixed.app d.abstr).app d.repr) (d.pred.map d.inclusion)

def presentation (E : Set (Sentence S)) : Presentation (institution O) :=
  ⟨d.target, (Term.map d.inclusion '' E) ∪ {d.inverse, d.rangeEq}⟩

/-- The existence premise can be proved by supplying a witness term
whose membership is a consequence of the parent assumptions. -/
def Admissible (E : Set (Sentence S)) : Prop :=
  ∀ M : Model S, (∀ p ∈ E, p.closed M = true) → ∃ y, d.pred.closed M y = true

end TypeDefinition
end Silmaril.Logic.HOL4
