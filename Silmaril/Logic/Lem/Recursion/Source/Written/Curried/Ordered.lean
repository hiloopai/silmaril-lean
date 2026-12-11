module

public import Silmaril.Logic.Lem.Recursion.Source.Written.Curried.Lists

/-! # Interpret ordered list matches from the values of their original arms -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Source.Written.Curried
open Core Spine Spine.Ordered
open Elaboration (World Scope)
variable {w : World} {s : Scope} {b : Source.Binding} {ps : List String} {a u t : Ty ps.length}
  {slot : Qualified.Slot w.frame s b ps u}

def qualified : Qualified.Clauses slot a → Dispatch w ps slot.type
  | .whole _ rhs _ z =>
    ⟨[(slot.small rhs z).child], fun δ v f dm => v (0 : Fin 1) (((emptyEnv δ).push (f dm)).push dm)⟩
  | .singleton pos _ p z u c =>
    ⟨[(slot.small p.empty z).child, (slot.small p.short u).child, (slot.large p.tl p.long c).child],
      fun δ v f dm => pos.diagonal fun xs =>
        let ρ := ((emptyEnv δ).push (f dm)).push dm
        match xs with
        | [] => v (0 : Fin 3) ρ
        | [x] => v (1 : Fin 3) ρ x
        | x :: y :: ys =>
          let η := (((emptyEnv δ).push (a := .list a) (y :: ys)).push (f dm)).push dm
          pos.restoreValue p.shadow (v (2 : Fin 3) η x)⟩
  | .list pos p _ z c =>
    ⟨[(slot.small (p.rhs p.base) z).child, (slot.large p.tl p.stepRhs c).child],
      fun δ v f dm => pos.diagonal fun xs =>
        match xs with
        | [] => v (0 : Fin 2) (((emptyEnv δ).push (f dm)).push dm)
        | x :: xt =>
          let η := (((emptyEnv δ).push (a := .list a) xt).push (f dm)).push dm
          pos.restoreValue p.reuses (v (1 : Fin 2) η x)⟩
  | .matrix l r p nn nc cn cc _ =>
    ⟨[(slot.small (p.rhs p.nn) nn).child, (slot.small (p.rhs p.nc) nc).child,
      (slot.small (p.rhs p.cn) cn).child, (slot.large p.tl p.step cc).child],
      fun δ v f dm => l.diagonal fun xs => r.diagonal fun ys =>
        let ρ := ((emptyEnv δ).push (f dm)).push dm
        match xs, ys with
        | [], [] => v (0 : Fin 4) ρ
        | [], _ :: _ => v (1 : Fin 4) ρ
        | _ :: _, [] => v (2 : Fin 4) ρ
        | x :: xt, y :: yt => v (3 : Fin 4) ((((emptyEnv δ).push (a := .list a) xt).push (f dm)).push dm) x y yt⟩

def guarded : {ps : List String} → {a t : Ty ps.length} →
    Guarded.Rows w.frame s b ps a t → Dispatch w ps t
  | _, _, _, .mk c z _ _ o p test yes =>
    let sh := Directives.Inline.shift Fin.elim0 o.sig.result
    ⟨[row (ls := [Source.name b]) (Elaboration.curry o.split.args c) (Indreln.Binders.rename sh test),
      row (ls := [Source.name b]) (o.split.rhs z) (Indreln.Binders.rename sh yes), o.nil.child, o.cons.child],
      fun δ v f => o.pos.diagonal fun xs =>
        let ρ := (emptyEnv δ).push f
        p.choose (v (0 : Fin 4) ρ) (v (1 : Fin 4) ρ) (match xs with
          | [] => v (2 : Fin 4) ρ
          | x :: xt => o.pos.restoreValue o.split.reuses
              (v (3 : Fin 4) (((emptyEnv δ).push (a := .list o.elt) xt).push f) x))⟩

def pair (p : PairShape s b) {y r : Ty ps.length}
    (z e : Term w.frag (one (binary a y r)) (binary a y r))
    (c : Term w.frag (rowCtx a (binary a y r)) (.arr a (branch y (binary a y r)))) :
    Option Surface.Expr → Dispatch w ps (binary a y r)
  | none =>
    ⟨[row (ls := [Source.name b, p.tl]) p.step c, row (ls := [Source.name b]) (p.rhs p.other) e],
      fun δ v f xs ys => match xs, ys with
        | x :: xt, h :: yt => v (0 : Fin 2) (((emptyEnv δ).push (a := .list a) xt).push f) x h yt xs ys
        | _, _ => v (1 : Fin 2) ((emptyEnv δ).push f) xs ys⟩
  | some rhs =>
    ⟨[row (ls := [Source.name b, p.tl]) p.step c, row (ls := [Source.name b]) (p.rhs rhs) z,
      row (ls := [Source.name b]) (p.rhs p.other) e],
      fun δ v f xs ys => match xs, ys with
        | x :: xt, h :: yt => v (0 : Fin 3) (((emptyEnv δ).push (a := .list a) xt).push f) x h yt xs ys
        | [], [] => v (1 : Fin 3) ((emptyEnv δ).push f) xs ys
        | _, _ => v (2 : Fin 3) ((emptyEnv δ).push f) xs ys⟩

def ordered : {a t : Ty ps.length} → Template w.frame s b ps a t → Dispatch w ps t
  | _, _, .whole _ rhs _ z => single b rhs z
  | _, _, .qualified c => qualified c
  | _, _, .guarded c => guarded c
  | _, _, .pair p z e c _ => pair p z e c p.empty?
  | a, _, .fallback pos _ p z c =>
    ⟨[row (ls := [Source.name b]) p.empty z, row (ls := [Source.name b, p.tail]) p.nonempty c],
      fun δ v f => pos.diagonal fun xs => match xs with
        | x :: xt => v (1 : Fin 2) (((emptyEnv δ).push (a := .list a) xt).push f) x
        | [] => v (0 : Fin 2) ((emptyEnv δ).push f)⟩
  | a, _, .nested p z u c =>
    ⟨[row (ls := [Source.name b]) p.short u, row (ls := p.locals) (p.rhs p.more) c.source,
      row (ls := [Source.name b]) (p.rhs p.empty) z],
      fun δ v f xs =>
        let ρ := (emptyEnv δ).push f
        match xs with
        | [x] => v (0 : Fin 3) ρ x xs
        | x :: y :: ys => v (1 : Fin 3) (((ρ.push x).push y).push (a := .list a) ys) xs
        | [] => v (2 : Fin 3) ρ xs⟩
  | a, _, .matrix l r p nn nc cn cc _ =>
    ⟨[row (ls := [Source.name b]) (p.rhs p.nn) nn, row (ls := [Source.name b]) (p.rhs p.nc) nc,
      row (ls := [Source.name b]) (p.rhs p.cn) cn, row (ls := [Source.name b, p.tl]) p.step cc],
      fun δ v f => l.diagonal fun xs => r.diagonal fun ys =>
        let ρ := (emptyEnv δ).push f
        match xs, ys with
        | [], [] => v (0 : Fin 4) ρ
        | [], _ :: _ => v (1 : Fin 4) ρ
        | _ :: _, [] => v (2 : Fin 4) ρ
        | x :: xt, y :: yt => v (3 : Fin 4) (((emptyEnv δ).push (a := .list a) xt).push f) x y yt⟩
  | a, _, .boundary (b := y) k _ =>
    let p := k.shape
    ⟨[row (ls := [Source.name b]) (p.rhs [] p.nn) k.nn,
      row (ls := [Source.name b, p.x.name]) (p.rhs [p.x.head] p.cn) k.cn,
      row (ls := [Source.name b, p.y.name]) (p.rhs [p.y.head] p.nc) k.nc,
      row (ls := [Source.name b, p.u.name]) (p.rhs [p.u.head, p.v.head, p.v.tail] p.cc) k.cc],
      fun δ v f => k.left.diagonal fun xs => k.right.diagonal fun ys =>
        match xs, ys with
        | [], [] => v (0 : Fin 4) ((emptyEnv δ).push f)
        | x :: xt, [] => v (1 : Fin 4) (((emptyEnv δ).push (a := .list a) xt).push f) x
        | [], h :: yt => v (2 : Fin 4) (((emptyEnv δ).push (a := .list y) yt).push f) h
        | x :: xt, h :: yt => v (3 : Fin 4) (((emptyEnv δ).push (a := .list a) xt).push f) x h yt⟩

end Silmaril.Logic.Lem.Recursion.Source.Written.Curried
