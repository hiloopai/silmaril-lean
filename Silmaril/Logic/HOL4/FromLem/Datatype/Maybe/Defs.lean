module

public import Silmaril.Logic.HOL4.FromLem.Datatype.Imports
public import Silmaril.Logic.HOL4.FromLem.Names.Pin
public import Silmaril.Logic.Lem.Datatype.Simple.Thms
public import Silmaril.Logic.Lem.Surface.Defs

@[expose] public section

/-! # The option theory imported by Lem's Maybe library -/

namespace Silmaril.Logic.HOL4.FromLem.Datatype.Maybe

open Lem

abbrev decl : Core.Datatype.Decl := ⟨["Maybe"], "maybe", 1, [⟨"Nothing", [], 0⟩, ⟨"Just", [0], 0⟩]⟩

abbrev group := Lem.Datatype.Simple.group decl
def checked := Lem.Datatype.Simple.checked decl ⟨0, rfl⟩

def head : QName := ⟨"option", "option"⟩
def nothing : Mapping.Route := ⟨["Maybe", "Nothing"], ⟨"option", "NONE"⟩, .imported⟩
def just : Mapping.Route := ⟨["Maybe", "Just"], ⟨"option", "SOME"⟩, .imported⟩
def casesKey : QName := ⟨"option", "option_CASE"⟩
def constants := [nothing.target, just.target, casesKey]
def plan : Mapping.Plan := ⟨[nothing, just], by decide⟩

variable {O : TypeOps} (B : Library O) (fresh : O head = none)

def pin : B.Pin :=
  ⟨⟨decl.head, Fin.elim0⟩, head, by decide, by decide, by decide, by decide, fresh⟩

def optionTy {n} (a : Ty (pin B fresh).ops n) : Ty (pin B fresh).ops n :=
  .arg (.op head 1 rfl (by decide)) a

def noneScheme : Scheme (pin B fresh).ops :=
  ⟨1, optionTy B fresh (.var 0), by change ∀ i : Fin 1, i ∈ [0]; decide⟩

def someScheme : Scheme (pin B fresh).ops :=
  ⟨1, .arr (.var 0) (optionTy B fresh (.var 0)), by change ∀ i : Fin 1, i ∈ [0, 0]; decide⟩

def caseScheme : Scheme (pin B fresh).ops :=
  ⟨2, .arr (optionTy B fresh (.var 1)) (.arr (.var 0) (.arr (.arr (.var 1) (.var 0)) (.var 0))),
    by change ∀ i : Fin 2, i ∈ [1, 0, 1, 0, 0]; decide⟩

def nName : FreshName (Signature.empty (pin B fresh).ops) := ⟨nothing.target, by decide, rfl⟩
def jName : FreshName ((nName B fresh).declare (noneScheme B fresh)) := ⟨just.target, by decide, rfl⟩
def ctors := (jName B fresh).declare (someScheme B fresh)
def cName : FreshName (ctors B fresh) := ⟨casesKey, by decide, rfl⟩
def sig := (cName B fresh).declare (caseScheme B fresh)

abbrev root := Lem.Datatype.Simple.root decl
abbrev no := Lem.Datatype.Simple.tag decl 0
abbrev yes := Lem.Datatype.Simple.tag decl 1

def bindings : Bindings group Fin.elim0 plan (pin B fresh).library (ctors B fresh) :=
  fun i c => (lookup group Fin.elim0 plan (pin B fresh).library (ctors B fresh) i c).get (by
    have : i = root := Fin.eq_zero i
    subst i; rcases c with ⟨_ | _ | k, hk⟩ <;> try rfl
    change k + 2 < 2 at hk; omega)

end Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
