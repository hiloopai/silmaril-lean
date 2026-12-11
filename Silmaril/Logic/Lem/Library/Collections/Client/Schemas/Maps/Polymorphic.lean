module

public import Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps.Lookup

/-! # Typed comparison methods and polymorphic map sentences -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
open Core Elaboration Literals
open Indreln.Source.Adapter (maybeTy)
variable {w : World} (i : Input w) {n d : Nat} {Γ : Ctx n d} {a : Ty n}

abbrev cmp (x : Ty n) := x.arr (x.arr .bool)
abbrev dict (x : Ty n) := (cmp x).prod ((cmp x).prod .bool)

structure Comparison (Γ : Ctx n d) (a : Ty n) where
  term : Term w.frag Γ (cmp a)
  law : letI := types i.base
    ∀ δ ρ x y, term.eval i.model δ ρ x y = true ↔ x = y

def structural (Q : Full i) : Comparison i Γ a :=
  letI := types i.base
  ⟨.lam (i.L.singleton (.full Q) (.var 0)), fun δ ρ x y =>
    Sugar.eval_singleton i.L δ (ρ.push (a := a) x) (.full Q) (.var 0) y⟩

def boolean : Comparison i Γ .bool :=
  letI := types i.base
  ⟨i.L.binary .equiv, fun δ ρ x y =>
    (Sugar.eval_binary i.L δ ρ .equiv x y).trans Bool.eq_iff_iff.symm⟩

def projected (g : Comparison i Γ a) (tail : Term w.frag Γ ((cmp a).prod .bool)) :
    Comparison i Γ a :=
  letI := types i.base
  ⟨.app ((Data.fst _ _).map i.L.data.hom) (lem_app% ((Data.pair _ _).map i.L.data.hom) [g.term, tail]), by
    intro δ ρ x y
    simp only [Term.eval, Term.eval_map, i.L.data.agrees]
    exact g.law δ ρ x y⟩

def exposeMethod (w : World) (v : Term w.frag Γ a) :=
  let f := Directives.Inline.expand (Recursion.Ranked.savedRules w).templates (Γ := Γ) (a := a)
  f (f (f (f v)))

abbrev K : Ty 2 := .param 0
abbrev V : Ty 2 := .param 1
abbrev KV := mapTy K V

abbrev lookupCtx : Ctx 2 3 := (Ctx.push Fin.elim0 K |>.push .bool).push (dict V)
abbrev memberCtx : Ctx 2 4 := (Ctx.push Fin.elim0 K |>.push (dict K) |>.push .bool).push .bool
abbrev insertCtx (first : Ty 2) : Ctx 2 7 :=
  (Ctx.push Fin.elim0 KV |>.push V |>.push K |>.push K |>.push (dict K) |>.push .bool).push first

def lookupEmpty (o : Options i) (l : Slot i .lookup) (z : Slot i .mapEmpty)
    (eq : Comparison i lookupCtx (maybeTy V)) : Sentence w.frag :=
  let x : Term w.frag lookupCtx (maybeTy V) := lem_app% (lookup l.val K V) [.var 1, .var 2, .app (empty z.val K V) (.var 1)]
  ⟨2, 3, lookupCtx, lem_app% eq.term [x, nothing o V]⟩

def lookupInsert (o : Options i) (l : Slot i .lookup) (s : Slot i .mapInsert)
    (eq : Comparison i (insertCtx (dict V)) (maybeTy V)) (Q : Full i) : Sentence w.frag :=
  letI := types i.base
  let m : Term w.frag (insertCtx (dict V)) KV := lem_app% (insert s.val K V) [.var 1, .var 4, .var 5, .var 6]
  let get : Term w.frag (insertCtx (dict V)) (.arr KV (maybeTy V)) := lem_app% (lookup l.val K V) [.var 1, .var 3]
  let same : Term w.frag (insertCtx (dict V)) .bool := .app (i.L.singleton (.full Q) (.var 3)) (.var 4)
  let y := Pattern.branch i.L.data same (.app (just o V) (.var 5)) (.app get (.var 6))
  ⟨2, 7, insertCtx (dict V), lem_app% eq.term [.app get m, y]⟩

def memberEmpty (s : Slot i .member) (r : Slot i .domain) (z : Slot i .mapEmpty) : Sentence w.frag :=
  letI := types i.base
  let m : Term w.frag memberCtx KV := .app (empty z.val K V) (.var 0)
  let keys : Term w.frag memberCtx (set K) := lem_app% (domain r.val K V) [.var 0, .var 1, m]
  ⟨2, 4, memberCtx, i.L.neg (lem_app% (member s.val K) [.var 1, .var 3, keys])⟩

def memberInsert (s : Slot i .member) (r : Slot i .domain) (x : Slot i .mapInsert)
    (eq : Comparison i (insertCtx .bool) .bool) (Q : Full i) : Sentence w.frag :=
  letI := types i.base
  let m : Term w.frag (insertCtx .bool) KV := lem_app% (insert x.val K V) [.var 0, .var 4, .var 5, .var 6]
  let hit : Term w.frag (insertCtx .bool) KV → Term w.frag (insertCtx .bool) .bool := fun y =>
    lem_app% (member s.val K) [.var 1, .var 3, lem_app% (domain r.val K V) [.var 0, .var 1, y]]
  let same : Term w.frag (insertCtx .bool) .bool := .app (i.L.singleton (.full Q) (.var 3)) (.var 4)
  ⟨2, 7, insertCtx .bool, lem_app% eq.term [hit m, lem_app% (i.L.binary .disj) [same, hit (.var 6)]]⟩

end Silmaril.Logic.Lem.Library.Collections.Client.Schemas.Maps
