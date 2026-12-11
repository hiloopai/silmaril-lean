module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Comprehension.Thms

/-! # The selected order fields in Set.split and Basic_classes.pairLess -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
open Core Elaboration Literals Equations Enumeration Comprehension
open Standard.VerifiedTargets.Emitted.Comparison (cond Match)
variable {w : World} {n d : Nat} {Γ : Ctx n d} {a b : Ty n}

def pair (x : Term w.frag Γ a) (y : Term w.frag Γ b) : Term w.frag Γ (a.prod b) :=
  lem_app% ((Data.pair a b).map w.data) [x,y]

def fst (p : Term w.frag Γ (a.prod b)) : Term w.frag Γ a := .app ((Data.fst a b).map w.data) p
def snd (p : Term w.frag Γ (a.prod b)) : Term w.frag Γ b := .app ((Data.snd a b).map w.data) p

def strict (D : Term w.frag Γ (ord a)) (greater : Bool) : Term w.frag Γ (Basic.cmpTy a) :=
  if greater then Classes.Dictionary.project (ts := fields a) w.data D 3
  else Classes.Dictionary.project (ts := fields a) w.data D 1

abbrev param (u : Ty 1) := Ty.bool.arr ((ord Var).arr (Var.arr (Pred.arr u)))
abbrev shape := Pred.prod Pred
abbrev withMember := Pred.prod (.prod .bool Pred)
abbrev ctx := (((Ctx.push Fin.elim0 .bool).push (ord Var)).push Var).push Pred

variable {L : LogicLib w} {k : Codec w} {Q : Full w} (F : Filter L k Q)

def side (greater : Bool) : Term w.frag ctx Pred :=
  lem_app% (Term.global ⟨_, F.sym, Ty.param⟩) [.var 3, .app (strict (a := Var) (.var 2) greater) (.var 1), .var 0]

def split : Body w.frag ⟨1,param shape⟩ :=
  .lam (.lam (.lam (.lam (pair (side F true) (side F false)))))

def splitMember (m : Symbol w .member) : Body w.frag ⟨1,param withMember⟩ :=
  let test : Term w.frag ctx .bool := lem_app% (inst m) [.var 3,.var 1,.var 0]
  .lam (.lam (.lam (.lam (pair (side F false) (pair test (side F true))))))

abbrev Checked := Match ["Set","split"] (split F)
abbrev CheckedMember (m : Symbol w .member) := Match ["Set","splitMember"] (splitMember F m)

structure Variants {t r fs} {p : Standard.Prepared t} (b : DevelopmentWith r p.types fs)
    (part : Component p.rules r p.types) where
  full : Full b.world
  filter : Filter (logic p b) (codec p b part) full
  member : Symbol b.world .member
  plain : Checked filter
  withTest : CheckedMember filter member
  realized : Realized .member (Schemas.member p.carriers) b.world.frame

abbrev pairTy := (ord left).arr ((ord right).arr (Basic.cmpTy both))
abbrev pairCtx := ((Ctx.push Fin.elim0 (ord left)).push (ord right)).push (both.prod both)

/-- The compiled tuple pattern selects the same expression on both branches. -/
def less (w : World) : Body w.frag ⟨2,pairTy⟩ :=
  let p : Term w.frag pairCtx (both.prod both) := .var 0
  let x := fst p
  let y := snd p
  let D : Term w.frag pairCtx (ord left) := .var 2
  let E : Term w.frag pairCtx (ord right) := .var 1
  let l := lem_app% (strict D false) [fst x, fst y]
  let le := lem_app% (weak D) [fst x, fst y]
  let r := lem_app% (strict E false) [snd x, snd y]
  let rhs := cond l (.bool true) (cond le r (.bool false))
  let guard (u : Term w.frag pairCtx .bool) := cond u u (.bool false)
  let leaf := guard (.bool true)
  let gate := guard (cond (.bool true) (guard leaf) (.bool false))
  let body := cond gate rhs rhs
  .lam (.lam (.app (.lam (.lam (.lam (.app (.var 2) (pair (.var 1) (.var 0)))))) (.lam body)))

abbrev Less (w : World) := Match ["Basic_classes","pairLess"] (less w)

def greater (l : Less w) : Body w.frag ⟨2,pairTy⟩ :=
  .lam (.lam (.lam (.lam (lem_app% (Term.global ⟨_,l.sym,Ty.param⟩) [.var 3,.var 2,.var 0,.var 1]))))

abbrev Greater (l : Less w) := Match ["Basic_classes","pairGreater"] (greater l)

def lex {α β : Type} (lt le : α → α → Bool) (lt' : β → β → Bool) (x y : α × β) :=
  if lt x.1 y.1 then true else if le x.1 y.1 then lt' x.2 y.2 else false

variable {F}
variable {a : Ty 0}

abbrev element : Ty 0 := Scalar.natural
abbrev point := element.prod element

def method (l : Less w) (g : Greater l) (gt : Bool) (A B : Closed w (ord element)) :
    Closed w (Basic.cmpTy point) :=
  lem_app% (Term.global ⟨_, if gt then g.sym else l.sym, fun _ => element⟩) [A,B]

def ordered {α : Type} (gt : Bool) (l le r : α → α → Bool) (x y : α × α) :=
  if gt then lex l le r y x else lex l le r x y

def call (u : Checked F) (z : Closed w .bool) (D : Closed w (ord a)) (p : Closed w a) (s : Closed w (set a)) :
    Closed w ((set a).prod (set a)) :=
  lem_app% (Term.global ⟨_,u.sym,fun _ => a⟩) [z,D,p,s]

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Finite.Split
