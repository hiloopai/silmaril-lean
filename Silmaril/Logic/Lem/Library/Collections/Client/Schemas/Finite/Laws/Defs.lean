module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Thms

/-! # Templates for the polymorphic Set size, filter and subset laws -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws
open Core Elaboration Literals Equations Choice
open Lists.Inline.Literal (ident)
variable {w : World} {d : Nat} {Γ : Ctx 1 d} (L : LogicLib w) (Q : Full w) (k : Codec w)
  {e : Structural L Q} {key : Key} {f : SetEqual L Q e} (g : Factory L Q f key)

abbrev dictCtx : Ctx 1 1 := Ctx.push Fin.elim0 .bool
abbrev filterCtx : Ctx 1 4 := (((Ctx.push Fin.elim0 predTy).push Pred).push Var).push .bool

def equal (z : Term w.frag Γ .bool) (x y : Term w.frag Γ Pred) : Term w.frag Γ .bool :=
  let a := Basic.cmpTy Pred
  lem_app% ((Data.fst a (a.prod .bool)).map w.data) [.app (ident _ g.sym) z, x, y]

def every {u : Ty 1} (body : Term w.frag (Γ.push u) .bool) : Term w.frag Γ .bool :=
  letI := w.types
  .app (Q.all u) (bindValue L (.bool true) body)

def subsetEq (s : Symbol w .subset) : Sentence w.frag :=
  letI := w.types
  let a : Term w.frag setsCtx .bool := lem_app% (inst s) [.var 0, .var 1, .var 2]
  let b : Term w.frag setsCtx .bool := lem_app% (inst s) [.var 0, .var 2, .var 1]
  ⟨1, 3, setsCtx, lem_app% (L.binary .equiv)
    [equal L Q g (.var 0) (.var 1) (.var 2), lem_app% (L.binary .conj) [a,b]]⟩

def filterEmpty (F : Filter L k Q) : Sentence w.frag :=
  letI := w.types
  let blank : Term w.frag (dictCtx.push predTy) Pred := .app k.write (.lam (.bool false))
  let x := lem_app% (ident _ F.sym) [.var 1, .var 0, blank]
  ⟨1, 1, dictCtx, every L Q (equal L Q g (.var 1) x blank)⟩

def filterInsert (F : Filter L k Q) (i : Symbol w .insert) : Sentence w.frag :=
  letI := w.types
  let fil : Term w.frag filterCtx (Pred.arr Pred) := lem_app% (ident _ F.sym) [.var 0, .var 3]
  let ins : Term w.frag filterCtx (Pred.arr Pred) := lem_app% (inst i) [.var 0, .var 1]
  let rest := Term.app fil (.var 2)
  ⟨1, 4, filterCtx, equal L Q g (.var 0) (.app fil (.app ins (.var 2)))
    (Pattern.branch L.data (.app (.var 3) (.var 1)) (.app ins rest) rest)⟩

/-- Ground methods and numeral literals under the polymorphic binders. -/
def liftClosed {a : Ty 0} (x : Closed w a) : Term w.frag Γ (a.subst Fin.elim0) :=
  Indreln.Binders.rename (fun i => i.elim0)
    (Directives.Inline.instantiate (Δ := Fin.elim0) Fin.elim0 (fun i => i.elim0) x)

def subsetDef (s : Symbol w .subset) (m : Symbol w .member) (cmp : Closed w (Basic.cmpTy .bool)) : Sentence w.frag :=
  letI := w.types
  let point : Term w.frag (((dictCtx.push Pred).push Pred).push Var) .bool :=
    lem_app% (L.binary .imp) [lem_app% (inst m) [.var 3, .var 0, .var 2], lem_app% (inst m) [.var 3, .var 0, .var 1]]
  let x : Term w.frag ((dictCtx.push Pred).push Pred) .bool := lem_app% (liftClosed cmp) [lem_app% (inst s) [.var 2, .var 1, .var 0], every L Q point]
  ⟨1, 1, dictCtx, every L Q (every L Q x)⟩

variable (u : Symbol w .size) (cmp : Closed w (Basic.cmpTy .nat)) (n : Closed w .nat)

def nullSize (no : Null L Q k g) : Sentence w.frag :=
  letI := w.types
  let a : Term w.frag (dictCtx.push Pred) .bool := lem_app% (ident _ no.sym) [.var 1, .var 0]
  let rhs : Term w.frag (dictCtx.push Pred) .bool := lem_app% (liftClosed cmp) [lem_app% (inst u) [.var 1, .var 0], liftClosed n]
  ⟨1, 1, dictCtx, every L Q (lem_app% (L.binary .imp) [a, rhs])⟩

def singletonSize (s : One L k Q) : Sentence w.frag :=
  let body : Term w.frag (dictCtx.push Var) .bool :=
    lem_app% (liftClosed cmp) [lem_app% (inst u) [.var 1, lem_app% (ident _ s.sym) [.var 1, .var 0]], liftClosed n]
  ⟨1, 1, dictCtx, every L Q body⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Laws
