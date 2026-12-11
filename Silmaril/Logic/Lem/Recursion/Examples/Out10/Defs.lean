module

public import Silmaril.Logic.Lem.Indreln.Source.Comparison.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Examples.Defs
public import Silmaril.Logic.Lem.Library.Lists.Inline.Check.Defs

/-! # The three Out10 reduction rules over the original lexical symbols -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Indreln
open Elaboration (World Scope Publication)
open Library.Lists.Inline.Check (resolve)

abbrev header (old : List TypeCtor) : Datatype.Header := ⟨["Out10"], ["term"], 0, 0, old⟩
abbrev tm : Ty 0 := (header []).self Datatype.Adapter.anchor 0
abbrev str : Ty 0 := Indreln.Source.Examples.str
abbrev key (x : String) := ["Out10", x]
abbrev unary := tm.arr tm
abbrev substitution := tm.arr (str.arr unary)
abbrev Named (w : World) (x : String) (a : Ty 0) := Library.Lists.Inline.Check.Symbol w (key x) a

structure Symbols (w : World) where
  var : Named w "T_var" (str.arr tm)
  lam : Named w "T_lam" (str.arr unary)
  app : Named w "T_app" (tm.arr unary)
  isVal : Named w "is_val_of_term" (tm.arr .bool)
  subst : Named w "tsubst_term" substitution

def symbols? (w : World) : Option (Symbols w) := do
  return ⟨← resolve w _ _, ← resolve w _ _, ← resolve w _ _, ← resolve w _ _, ← resolve w _ _⟩

abbrev sig : Indreln.Signature 0 1 := fun _ => ⟨2, fun _ => tm⟩

variable {w : World} (z : Symbols w) {d : Nat} {Γ : Ctx 0 d}

def pair (x y : Term w.frag Γ tm) : Atom w.frag sig Γ := ⟨0, fun j => if j = 0 then x else y⟩

def application (x y : Term w.frag Γ tm) : Term w.frag Γ tm :=
  .app (.app (Binders.global z.app.sym) x) y

def ax : Indreln.Rule w.frag sig where
  name := "ax_app"
  locals := ⟨3, fun j => if j = 0 then str else tm⟩
  premise := .test (.app (Binders.global z.isVal.sym) (.var 2))
  head := pair (application z (.app (.app (Binders.global z.lam.sym) (.var 0)) (.var 1)) (.var 2))
    (.app (.app (.app (Binders.global z.subst.sym) (.var 2)) (.var 0)) (.var 1))

def left : Indreln.Rule w.frag sig where
  name := "ctx_app_fun"
  locals := ⟨3, fun _ => tm⟩
  premise := .call (pair (.var 0) (.var 2))
  head := pair (application z (.var 0) (.var 1)) (application z (.var 2) (.var 1))

def right : Indreln.Rule w.frag sig where
  name := "ctx_app_arg"
  locals := ⟨3, fun _ => tm⟩
  premise := .both (.test (.app (Binders.global z.isVal.sym) (.var 0))) (.call (pair (.var 1) (.var 2)))
  head := pair (application z (.var 0) (.var 1)) (application z (.var 0) (.var 2))

def block : Block w.frag sig where
  names _ := "reduce"
  rules := [ax z, left z, right z]
  wf := by
    change 0 < 1 ∧ ["reduce"].Nodup ∧ ["ax_app","ctx_app_fun","ctx_app_arg"].Nodup ∧
      ∀ i : Fin 1, i ∈ [0,0,0]
    decide

abbrev Value (T : TypeModel) := @Val _ T Fin.elim0 tm
abbrev Name (T : TypeModel) := @Val _ T Fin.elim0 str

abbrev variableOf : Name w.types → Value w.types := z.var.value Fin.elim0
abbrev lambda : Name w.types → Value w.types → Value w.types := z.lam.value Fin.elim0
abbrev applyTerm : Value w.types → Value w.types → Value w.types := z.app.value Fin.elim0
abbrev substitute : Value w.types → Name w.types → Value w.types → Value w.types := z.subst.value Fin.elim0
abbrev valueTest : Value w.types → Bool := z.isVal.value Fin.elim0

abbrev reduction := tm.arr (tm.arr .bool)

/-- A law about the actual predicate symbol in the same world as the
constructors, value test and substitution. -/
def Exact (r : Named w "reduce" reduction) : Prop :=
  ∀ a b, r.value Fin.elim0 a b = true ↔
    (fun j => if j = 0 then a else b) ∈ (block z).denotes w.runtime Fin.elim0 0

end Silmaril.Logic.Lem.Recursion.Examples.Out10
