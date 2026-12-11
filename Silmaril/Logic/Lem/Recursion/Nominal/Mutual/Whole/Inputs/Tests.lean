module

import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Read
import all Silmaril.Logic.Lem.Shallow.Standard

/-! # A local primitive contract must account for dependencies -/

namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Tests
open Core Elaboration Standard.Denotation.Whole
open scoped Shallow
set_option maxRecDepth 65000

private def inputs := lem_files% [
  "tree.lem" => "type tree = Tip | Step of tree
let initial = true
let rec walk (t:tree) : bool = match t with
| Tip -> initial
| Step x -> walk x
end"]

private def a := (Shallow.success (Standard.prepare .hol inputs.val) (by lem_rfl)).val
private abbrev policy := (Written.rules a.groups .hol).union a.rules rfl
private def hooks := (Written.adapter a).hooks
private def dev : DevelopmentWith policy a.types inputs.val := (inputs.link _ _ hooks (by lem_rfl)).development
private def site : CrossTarget.Scheduled.Site dev.world :=
  ((CrossTarget.Scheduled.sites dev.files).find? (·.pub.values.contains "walk")).get (by lem_rfl)
private abbrev w := site.before
private abbrev s := site.scope
private abbrev d := site.decl

private theorem hr : w.rules = some policy := by lem_rfl
private theorem hd : w.types = a.types := by lem_rfl
private def x := (group? a.groups .hol s d.val).get (by lem_rfl)
private def go : Recur w s.visible [] :=
  synthUsing w (hooks.runGroup w hr hd) s.visible [] 32
private def b := (Shallow.success (x.bodies go) (by lem_rfl)).val
private def u := (Written.checkRows a
  (Component.right (a := Written.rules a.groups .hol) (b := a.rules) rfl) w hr hd x b.val go).get (by lem_rfl)

private abbrev flag : Scheme := ⟨0, .bool⟩
private def other (q : World) : @Model q.types q.frag :=
  fun σ c => if eq : σ = flag then
    match Classes.Link.qualified? q ["Tree", "initial"] ⟨flag, []⟩ with
    | some k => if (q.symbolEq flag (eq ▸ c) k.val).isSome then eq.symm ▸ (fun _ => false : TyEnv 0 → Bool)
        else q.runtime σ c
    | none => q.runtime σ c
  else q.runtime σ c

private def i : x.family.Id := Fin.cast (by lem_rfl) (0 : Fin 1)
private def tip : x.family.G.Tag i := Fin.cast (by lem_rfl) (0 : Fin 2)

private noncomputable def base {P t s d} {q : World} {x : Layout P t s d} {b : x.Terms q.frag}
    (u : Written.Capture x q.frame b) (M : @Model q.types q.frag)
    (h : x.family.G.Realizes q.types) (f : x.family.Table (I := q.types) Fin.elim0)
    (i : x.family.Id) (c : x.family.G.Tag i) (out : x.family.out i = .bool) : Bool :=
  letI := q.types
  cast (congrArg (Val Fin.elim0) out)
    (u.trees.rhs M Fin.elim0 (u.meaningAt M Fin.elim0) h f i c
      (fun j => ((x.family.G.args Fin.elim0 i c j).denote Fin.elim0).point)
      (fun j => ((x.family.pre.get j).denote Fin.elim0).point))

private theorem out : x.family.out i = .bool := by lem_rfl

private theorem before (h : x.family.G.Realizes w.types) (f : x.family.Table (I := w.types) Fin.elim0) :
    base (q := w) (x := x) (b := b.val) u w.runtime h @f i tip out = true := by lem_rfl

private theorem after (h : x.family.G.Realizes w.types) (f : x.family.Table (I := w.types) Fin.elim0) :
    base (q := w) (x := x) (b := b.val) u (other w) h @f i tip out = false := by lem_rfl

private def Common {P t s d} {q : World} {x : Layout P t s d} {b : x.Terms q.frag}
    (u : Written.Capture x q.frame b) (N : @Model q.types q.frag) : Prop :=
  ∃ (h : x.family.G.Realizes q.types) (f : x.family.Table (I := q.types) Fin.elim0),
    Written.Equations u.trees q.runtime Fin.elim0 (u.meaning Fin.elim0) h f ∧
    Written.Equations u.trees N Fin.elim0 (u.meaningAt N Fin.elim0) h f

private theorem impossible {P t s d} {q : World} {x : Layout P t s d} {b : x.Terms q.frag}
    (u : Written.Capture x q.frame b) (N : @Model q.types q.frag)
    (i : x.family.Id) (c : x.family.G.Tag i) (out : x.family.out i = .bool)
    (yes : ∀ h f, base u q.runtime h f i c out = true)
    (no : ∀ h f, base u N h f i c out = false) : ¬ Common u N := by
  rintro ⟨h, f, old, new⟩
  have eq : base u q.runtime h f i c out = base u N h f i c out :=
    congrArg _ ((old i c _ _).symm.trans (new i c _ _))
  cases (yes h f).symm.trans (eq.trans (no h f))

/-- A test of the local input law. The changed symbol no longer
satisfies the earlier definition, so this is not a second model of
the entire file. Even at the local cut there is no common table. -/
example : ¬ Common (q := w) u (other w) :=
  impossible (q := w) u (other w) i tip out before after

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Inputs.Tests
