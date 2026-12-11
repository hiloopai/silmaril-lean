module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Defs

/-! # The two polymorphic choice claims and the actual equality dictionaries -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
open Core Elaboration Literals
open Standard.VerifiedTargets.Emitted.Comparison (Match match?)
open Lists.Inline.Literal (ident)
open Ordered.Consumer (dict)

abbrev equalityTy := (dict Var).arr (Basic.cmpTy Var)
abbrev setEqTy := Ty.bool.arr (Basic.cmpTy Pred)
abbrev factoryTy := Ty.bool.arr (dict Pred)
abbrev nullTy := Ty.bool.arr (Pred.arr .bool)
abbrev singCtx : Ctx 1 2 := (Ctx.push Fin.elim0 .bool).push (dict Var)

variable {w : World} (L : LogicLib w) (Q : Full w) (k : Codec w)

abbrev Structural := letI := w.types; Match Basic.Op.structural.key (Basic.structural L Q)

def equalBody (e : Structural L Q) : Body w.frag ⟨1, equalityTy⟩ := .lam (ident _ e.sym)

def setBody (e : Structural L Q) : Body w.frag ⟨1, setEqTy⟩ :=
  .lam (.global ⟨_, e.sym, fun _ => Pred⟩)

abbrev Equal (e : Structural L Q) := Match ["Basic_classes","#inline:="] (equalBody L Q e)
abbrev SetEqual (e : Structural L Q) := Match ["Set","setEqual"] (setBody L Q e)

variable {e : Structural L Q}

def factory (f : SetEqual L Q e) : Body w.frag ⟨1, factoryTy⟩ :=
  letI := w.types
  let a := Basic.cmpTy Pred
  .lam (lem_app% ((Data.pair a (a.prod .bool)).map w.data)
    [.app (ident _ f.sym) (.var 0),
      lem_app% ((Data.pair a .bool).map w.data)
        [.lam (.lam (L.neg (lem_app% (ident _ f.sym) [.var 2, .var 1, .var 0]))), .bool true]])

abbrev Factory (f : SetEqual L Q e) (key : Key) := Match key (factory L Q f)

variable {key : Key} {f : SetEqual L Q e}

def nullBody (g : Factory L Q f key) : Body w.frag ⟨1, nullTy⟩ :=
  letI := w.types
  let a := Basic.cmpTy Pred
  .lam (.lam (lem_app% ((Data.fst a (a.prod .bool)).map w.data)
    [.app (ident _ g.sym) (.var 1), .var 0, .app k.write (.lam (.bool false))]))

abbrev Null (g : Factory L Q f key) := Match ["Set","null"] (nullBody L Q k g)

def sing (eq : Equal L Q e) (c : Symbol w .choose) : Sentence w.frag :=
  letI := w.types
  let body : Term w.frag (singCtx.push Var) .bool :=
    lem_app% (ident _ eq.sym) [.var 1, lem_app% (inst c)
      [.var 2, .app k.write (L.setLiteral (.full Q) [.var 0])], .var 0]
  ⟨1, 2, singCtx, .app (Q.all Var) (bindValue L (.bool true) body)⟩

def member {g : Factory L Q f key} (no : Null L Q k g) (c : Symbol w .choose) (m : Symbol w .member) :
    Sentence w.frag :=
  letI := w.types
  ⟨1, 2, context Pred, lem_app% (L.binary .imp)
    [L.neg (lem_app% (ident _ no.sym) [.var 0, .var 1]),
      lem_app% (inst m) [.var 0, lem_app% (inst c) [.var 0, .var 1], .var 1]]⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Choice
