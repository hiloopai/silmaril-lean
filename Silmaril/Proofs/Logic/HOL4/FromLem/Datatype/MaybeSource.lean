module

import all Silmaril.Logic.Lem.Surface.Parser.Declarations
import all Silmaril.Logic.Lem.Surface.Parser.Directives
import all Silmaril.Logic.Lem.Surface.Parser.Expressions
import all Silmaril.Logic.Lem.Surface.Parser.Patterns
import all Silmaril.Logic.Lem.Surface.Parser.Types
import all Silmaril.Logic.Lem.Surface.Parser.Basic
import all Silmaril.Logic.Lem.Surface.Lexer.Defs
import all Silmaril.Logic.Lem.Surface.Defs
import all Silmaril.Logic.Lem.Datatype.Source.Check
import all Silmaril.Logic.Lem.Datatype.Source.Types.Check
import all Silmaril.Logic.Lem.Datatype.Thms
import Mathlib.Data.List.Nodup
public import Silmaril.Logic.HOL4.FromLem.Datatype.Maybe.Source

namespace Silmaril.Proofs.Logic.HOL4.FromLem.Datatype

open Silmaril.Logic Silmaril.Logic.Lem
open Silmaril.Logic.HOL4.FromLem
open Silmaril.Logic.HOL4.FromLem.Datatype (Binding Bindings)
open Silmaril.Logic.HOL4.FromLem.Datatype.Maybe
open Lem.Datatype (Header Layout Body Group Field)

private def entries {H} (l : Layout H) := List.ofFn l.field

private theorem layout_inj {H} : Function.Injective (entries (H := H)) := by
  rintro ⟨n, f⟩ ⟨m, h⟩ eq
  have e : n = m := by simpa [entries] using congrArg List.length eq
  subst m
  cases List.ofFn_inj.mp eq
  rfl

private def shape {H} : Body H → Option (List String × List (List (Field H)))
  | .variant ns bs => some (ns, List.ofFn (fun i => entries (bs i)))
  | .record .. => none

private theorem same_group (g : Group (Lem.Datatype.Simple.header decl))
    (eq : shape (g.body (Lem.Datatype.Simple.root decl)) =
      shape (group.body (Lem.Datatype.Simple.root decl))) : g = group := by
  cases g with
  | mk body =>
    apply congrArg Lem.Datatype.Group.mk
    funext i
    have : i = Lem.Datatype.Simple.root decl := Fin.eq_zero i
    subst i
    change shape (body _) = _ at eq
    cases h : body (Lem.Datatype.Simple.root decl) with
    | record => rw [h] at eq; cases eq
    | variant ns bs =>
      rw [h] at eq
      have ⟨names, fields⟩ := Prod.mk.inj (Option.some.inj eq)
      subst ns
      apply congrArg (Body.variant _)
      exact funext fun j => layout_inj (congrFun (List.ofFn_inj.mp fields) j)

variable {O : HOL4.TypeOps} (B : Library O) (fresh : O head = none)

private theorem unique_binding (i c)
    (x y : Binding group Fin.elim0 plan (pin B fresh).library (ctors B fresh) i c) : x = y := by
  have unique : (plan.val.map (fun r => group.constructor? r.source)).Nodup := by decide
  have h := List.inj_on_of_nodup_map unique x.listed y.listed (x.resolved.trans y.resolved.symm)
  cases x; cases y; cases h; rfl

private theorem same (G : Group (Lem.Datatype.Simple.header decl))
    (b : Bindings G Fin.elim0 plan (pin B fresh).library (ctors B fresh)) (e : G = group) :
    (⟨_, G, b⟩ : Linked B fresh) = expected B fresh := by
  subst G
  have eq : b = bindings B fresh := funext fun i => funext fun c => unique_binding B fresh i c _ _
  rw [eq]; rfl

private theorem verify {f} (p : Surface.parseFile source = .ok f) (ok : (elaborate f).isSome)
    (rest : let g := (elaborate f).get ok
      ∃ us b, process g = some us ∧ inspect B fresh g us = some b ∧ ⟨_, g.batch.group, b.val⟩ = expected B fresh) :
    Verified B fresh := by
  obtain ⟨us, b, e⟩ := rest
  exact ⟨f, _, us, b, p, (Option.some_get ok).symm, e⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
public theorem parsed : Verified B fresh := by
  have p : Surface.parseFile source = Surface.parseFile source := rfl
  conv at p => rhs; cbv
  refine verify B fresh p (by decide +kernel) ?_
  intro g
  have u : process g = process g := rfl
  conv at u => rhs; cbv
  refine ⟨_, _, u, (Option.some_get ?_).symm, ?_⟩
  · rfl
  · exact same B fresh g.batch.group _ (same_group g.batch.group rfl)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
public theorem parsed_case (A C : HOL4.Ty (pin B fresh).ops 0) :
    translateCase B fresh A C caseText = some (maybeT B fresh A C) := by
  have p : Surface.parseFile caseText = Surface.parseFile caseText := rfl
  conv at p => rhs; cbv
  unfold translateCase
  rw [p]
  rfl

end Silmaril.Proofs.Logic.HOL4.FromLem.Datatype
