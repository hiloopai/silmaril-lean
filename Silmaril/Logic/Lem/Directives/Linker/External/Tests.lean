module

import Silmaril.Logic.Lem.Directives.Linker.External.Thms
import Silmaril.Logic.Lem.Directives.Linker.Hooks
import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare
import Silmaril.Logic.Lem.Directives.Linker.External.Sites
meta import Silmaril.Logic.Lem.Directives.Linker.External.Sites
meta import Lean.Util.CollectAxioms
import all Silmaril.Logic.Lem.Shallow.Notation
meta import Silmaril.Logic.Lem.Directives.Linker.External.Check
meta import Silmaril.Logic.Lem.Directives.Linker.Hooks
meta import Silmaril.Logic.Lem.Directives.Linker.Carriers.Prepare

/-! # Original source, typed holes and independent backend predicates -/

namespace Silmaril.Logic.Lem.Directives.Linker.External.Tests
open Core Elaboration Shallow

private def hooks (t : Surface.Target) :=
  ((External.adapter t .unit).combine (Linker.adapter t .unit) rfl).hooks

private def input := lem_files% ["sample.lem" =>
"val first : bool -> bool -> bool
let first x y = x
declare hol target_rep function first x y = special \"SND (%e,%e)\" y x
declare isabelle target_rep function first x y = special \"snd (%e,%e)\" y x
let call a b = first a b
assert p : call true false"]

private def hol := lem_link% input with _ TypeModel.unit (hooks .hol)
private def isa := lem_link% input with _ TypeModel.unit (hooks .isabelle)

example : (lem_claim% hol.development ["Sample", "p"]).Holds := by lem_rfl
example : (lem_claim% isa.development ["Sample", "p"]).Holds := by lem_rfl

set_option maxRecDepth 8192

private def cut := (CrossTarget.Scheduled.sites hol.development.files).head (by decide +kernel)
private def request : Option (Special .hol cut.scope cut.decl.val) := do
  let candidate ← propose .hol cut.scope cut.decl.span cut.decl.val
  let .inr a ← candidate.toOption | none
  return a

private def a := request.get (by lem_rfl)
private def prior := cut.before
private def replay := External.check (a := a) (w := prior) (s := cut.scope)
  (fun ps => synthUsing prior ((hooks .hol).runGroup prior
    (cut.through.rules_eq.symm.trans hol.development.files.extension.rules_eq)
    (cut.through.types_eq.symm.trans hol.development.files.extension.types_eq)) cut.scope.visible ps 64)
private def printer := (success replay (by lem_rfl)).val.val

example : cut.pub = publication false ["Sample", "first"] := by lem_rfl
example : printer.Checked := (success replay (by lem_rfl)).val.property
example : printer.holes.length = 2 := by lem_rfl

private def recipe? (j : Nat) : Option printer.Recipe :=
  if h : j < printer.holes.length then
    let i := ⟨j, h⟩
    if e : printer.types i = printer.result then some (cast (congrArg (Term prior.frag printer.types) e) (.var i)) else none
  else none

private def second := (recipe? 1).get (by lem_rfl)
private def wrong := (recipe? 0).get (by lem_rfl)
private theorem factor : printer.Factors second :=
  ((printer.factors? second prior.symbolEq).get (by lem_rfl)).down

example : (printer.factors? wrong prior.symbolEq).isSome = false := by lem_rfl

private def projection (D : TypeModel) (j : Fin 2) : Formats D :=
  fun t owner k fmt {_} {n} inputs result _ =>
    if t == .hol && owner == ["Sample"] && k == ["Sample", "first"] && fmt == "SND (%e,%e)" then
      if count : n = 2 then
        let i := j.cast count.symm
        if same : inputs i = result then some fun ρ => same ▸ ρ i else none
      else none
    else none

private def δ : TyEnv printer.params.length := fun _ => ⟨Bool, false⟩
private theorem backend : printer.Interprets (projection _ 1) δ second := by lem_rfl

example {m} {Γ : Ctx printer.params.length m} (args : Inline.Sub prior.frag printer.domains Γ)
    (ρ : @Env _ _ prior.types δ Γ) :
    letI := prior.types
    printer.use (projection _ 1) args δ ρ =
      some (printer.source δ (fun i => (args i).eval prior.runtime δ ρ)) :=
  printer.sound second _ args δ ρ factor backend

private def values {n} (D : TypeModel) (δ : TyEnv n) (b : Bool) (ty : Ty n) : @Val _ D δ ty :=
  match ty with
  | .bool => b
  | t => (@Ty.denote _ D δ t).point

private def reached : @Env _ _ prior.types δ printer.types :=
  fun i => values prior.types δ (i.val == 1) (printer.types i)

private def observe {n} (D : TypeModel) (δ : TyEnv n) (ty : Ty n) : @Val _ D δ ty → Bool :=
  match ty with
  | .bool => id
  | _ => fun _ => false

private def observed (j : Fin 2) :=
  (printer.lookup (projection _ j) δ).map fun op => observe prior.types δ printer.result (op reached)

example : ¬ printer.Interprets (projection _ 0) δ second := by
  intro h
  have e : observed 0 = observed 1 := by unfold observed; rw [h.trans backend.symm]
  exact (by decide +kernel : observed 0 ≠ observed 1) e

private def run (text : String) : Check (List Bool) := do
  let fs ← parseSources [("test.lem", text)]
  (linkFilesWith _ .unit (hooks .hol) fs).map fun b => b.claims.map (·.run)

private def intro := "val f [`alias`] : bool -> bool -> bool let f x y = x\n"
private def rep := "declare hol target_rep function alias x y = special "
private def valid := rep ++ "\"%e%e\" x x\n"
private def plain := "declare hol target_rep function f x y = x\n"

#guard (run (intro ++ valid ++ "assert p : alias true false")).toOption == some [true]
#guard (run (intro ++ rep ++ "\"lit\"")).isOk
#guard (run (intro ++ "declare hol target_rep function f x = special \"%e\" x")).isOk
#guard (run (intro ++ rep ++ "\"%e %e\" (if x then y else x) y")).isOk
#guard (run "val f : forall 'a 'b. 'a -> 'b -> 'a let f x y = x
  declare hol target_rep function f x y = special \"SND (%e,%e)\" y x").isOk
#guard !(run (intro ++ valid ++ plain)).isOk
#guard !(run (intro ++ plain ++ valid)).isOk
#guard !(run (intro ++ valid ++ valid)).isOk
#guard !(run (intro ++ rep ++ "\"%e\" missing let missing = true")).isOk
#guard !(run (intro ++ rep ++ "\"%e\" (x y)")).isOk
#guard !(run (intro ++ rep ++ "\"%e%e\" x")).isOk
#guard !(run (intro ++ rep ++ "\"\"")).isOk
#guard !(run (intro ++ "declare hol target_rep function f x x = special \"%e\" x")).isOk
#guard !(run (intro ++ "declare hol target_rep function f x y z = special \"%e\" z")).isOk
#guard !(run "declare hol target_rep function f x = special \"%e\" x let f x = x").isOk
#guard (Format.split "%%e%a%e%e".toList) == (['%'], [['%', 'a'], [], []])

namespace Sorted

private def go (text : String) : Check Bool := do
  let fs ← parseSources [("sorted.lem", text)]
  match Datatype.Adapter.prepare .isabelle .unit fs with
  | .error e => .error e
  | .ok plan =>
    let h := ((External.adapter .isabelle plan.types).combine (plan.adapter .isabelle) rfl).hooks
    (linkFilesWith _ plan.types h fs).map fun _ => true

#guard (go "type box 'a 'b 'c = Box of 'a * 'b * 'c
declare isabelle target_sorts box = _ `linorder`
val keep : forall 'a 'b 'c. box 'a 'b 'c -> box 'a 'b 'c
let keep x = x").isOk
#guard (go "type box 'a ''n 'b = Box of 'a
declare isabelle target_sorts box = _ `len` `linorder`").isOk
#guard !(go "type box 'a declare isabelle target_sorts box = _ `len`").isOk
#guard !(go "type box 'a declare isabelle target_sorts box = ``").isOk
#guard !(go "declare isabelle target_sorts box = `len` type box 'a").isOk
#guard !(go "type box 'a declare isabelle target_sorts box = _
  declare isabelle target_sorts box = `len`").isOk

-- Check the positions in the kernel using a mixed nominal builtin.
private def profile : Datatype.Source.Profile := ⟨[.ty, .length, .ty, .ty], ["a","b","c"], ["n"]⟩
private def ambient : Rules where
  target := .isabelle
  builtins := [profile.head [] "box"]
  typeBindings := [("box", profile.nominal [] "box")]
private def policy := ((External.adapter .isabelle .unit).combine
  (show Adapter ambient .unit from fun _ _ => {}) rfl).hooks
private def file := lem_files% ["sorted.lem" => "declare isabelle target_sorts box = _ `len` `linorder`"]
private def sorted := lem_link% file with _ TypeModel.unit policy
private def point := (CrossTarget.Scheduled.sites sorted.development.files).head (by decide +kernel)

private def sort? : Option (Sorts .isabelle point.scope point.decl.val) := do
  let proposed ← propose .isabelle point.scope point.decl.span point.decl.val
  let .inl sort ← proposed.toOption | none
  return sort

private def sort := sort?.get (by lem_rfl)
example : sort.key = ["box"] := by lem_rfl
example : sort.kinds = [.ty, .length, .ty, .ty] := by lem_rfl
example : List.ofFn (fun i => ((sort.annotate (fun _ => 0) (fun _ => Ty.nat (n := 0))).types i).2) =
    [none, some "linorder", none] := by lem_rfl

-- A deliberately restricted interpretation. It provides only positive
-- sizes and the natural-number order for this head in this backend.
private def supported {n} (name : String) : Ty n ⊕ Nat → Bool
  | .inr k => name == "len" && k > 0
  | .inl a => name == "linorder" && a == .nat

private def model : SortEnv := fun t owner c name {_} _ arg =>
  some (t == .isabelle && owner == ["Sorted"] && c == profile.head [] "box" && supported name arg)

private def instanceAt (width : Nat) (middle : Ty 0) :=
  sort.annotate (fun _ => width) (fun i => if i.val = 1 then middle else .bool)

private instance (label : Option String) (x : Ty 0 ⊕ Nat) :
    Decidable (sort.accepts model Fin.elim0 x label) := by
  cases label <;> simp only [Sorts.accepts, Sorts.holds, model, Option.getD_some] <;> infer_instance

example : sort.satisfied model Fin.elim0 (instanceAt 8 .nat) := by
  unfold Sorts.satisfied
  decide +kernel
example : ¬sort.satisfied model Fin.elim0 (instanceAt 0 .nat) := by
  unfold Sorts.satisfied
  decide +kernel
example : ¬sort.satisfied model Fin.elim0 (instanceAt 8 .bool) := by
  unfold Sorts.satisfied
  decide +kernel

end Sorted

-- The special format is excluded on HOL. Check its original scope,
-- including the plain arrow of a dictionary-taking method.
private def audit (text : String) : Option Bool :=
  (Standard.linkSources .hol [("test.lem", text)]).toOption.map fun b =>
    (Sites.audit (.standard b)).isOk

private def method := "class (Tag 'a) val f [`alias`] : 'a -> bool end\n"
private def tag := "declare tex target_rep function alias x = special \"%e\" x\n"
#guard audit (method ++ tag) == some true
#guard audit (method ++ tag ++ "declare tex target_rep function f x = special \"%e\" x") == some false
#guard audit (method ++ "declare tex target_rep function f d x = special \"%e\" x") == some false
#guard audit (method ++ "declare tex target_rep function f x = special \"%e\" later let later = true") == some false

run_elab do
  for name in [``External.adapter, ``Format.split_spec, ``Inputs.chunks, ``Inputs.lowered,
      ``Inputs.eval_use, ``Printer.factors?, ``Printer.sound, ``Sorts.kind_iff, ``Sorts.erase,
      ``Sorts.satisfied_iff, ``Sorts.sound, ``Sites.TermSite.sound, ``Sites.audit, ``Sites.Batch.covers] do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on unapproved axiom {ax}"

end Silmaril.Logic.Lem.Directives.Linker.External.Tests
