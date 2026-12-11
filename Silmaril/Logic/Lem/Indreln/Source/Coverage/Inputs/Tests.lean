module

import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Development.Examples.Thms
import Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Thms
import Silmaril.Logic.Lem.Standard.Thms
import Silmaril.Logic.Lem.Development.Targets.Equations.Instances
meta import Lean.Util.CollectAxioms

/-! # A joint target realization and a guard that depends on an open primitive -/

namespace Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Tests
open Core Development
open Elaboration (World Extension)
open scoped Shallow

set_option maxRecDepth 30000

namespace OpenGuard
open Development.Examples.Open (input table imported)
private abbrev base := World.start (Adapter.policy .hol) .unit
private abbrev w := base.batch input.names input.reference input.abstractModel

private def sources := lem_files% ["client.lem" => "import A
indreln [P : bool -> bool]
step : forall. A.input false ==> P true"]

private def job? : Option (Elaboration.Scope × Surface.Decl × Elaboration.Publication) := do
  let [fs] := sources.val | none
  let env := Elaboration.Namespace.table ["A"] [("input", ["A", "input"])] [] {}
  let scope := Elaboration.fileScope [("A", {exports := env, requires := []})] w fs "Client"
  let lay ← (Elaboration.layoutWith (Adapter.hooks .hol .unit).plan .hol (Elaboration.origin fs) 100 scope fs.decls).toOption
  let [.install ns d p] := lay.val.2 | none
  return (ns, d, p)

private def job := job?.get (by lem_rfl)
private def g := (Adapter.checkBatch .hol w job.1 job.2.1 job.2.2).toOption.get (by lem_rfl)
private def b := g.group.linked
private def program := (Adapter.compile b (fun _ => none) job.2.1.span (fun _ => 0)).toOption.get (by lem_rfl)
private def step := Extension.install w (program.package g.advertised) rfl

private noncomputable def evidence : Evidence w (w.install (program.package g.advertised)) job.1 job.2.1 job.2.2 :=
  ⟨Adapter.policy .hol, rfl, w, rfl, g.group, g.published, g.advertised, program.runtime,
    program.interprets, rfl, Syntax.read b⟩

private def old (x : Bool) : Interpretation w.frag := join (runtime base) (table x)
private theorem allowed (x : Bool) : old x ∈ imported.admitted :=
  Development.Examples.Open.imported_models.symm ▸ Set.mem_range_self x

private theorem permitted (x : Bool) :
    join (old x) program.runtime ∈ (follow freshReference step imported).admitted := by
  change _ ∈ (imported.extend Hom.left (freshReference (program.package g.advertised))).admitted
  erw [Contract.admitted_extend]
  exact ⟨allowed x, ⟨rfl, (program.package g.advertised).correct.symm⟩, fun _ h => h.elim⟩

private theorem plain : ¬ generates g.group.members := of_decide_eq_true (by lem_rfl)

private theorem guards : GuardsOnly g.group.members g.group.rules :=
  ((checkGuardsOnly _ _).toOption.get (by lem_rfl)).down

local instance : TypeModel := w.types
private def δ : TyEnv b.ps.length := fun _ => ⟨Bool, false⟩
private def k : Fin g.group.rules.length := ⟨0, of_decide_eq_true (by lem_rfl)⟩
private def ρ (j : Fin g.group.rules.length) : Env δ (b.clauses j).locals.types :=
  fun i => (((b.clauses j).locals.types i).denote δ).point
private def hit := (b.clauses k).head.fact w.runtime δ (ρ k)

private theorem fires : hit.2 ∈ b.block.denotes w.runtime δ hit.1 :=
  (b.guards_iff w.runtime δ guards _ _).mpr ⟨k, ρ k, by lem_rfl, rfl⟩

private theorem disabled : hit.2 ∉ b.block.denotes (old false).terms δ hit.1 := by
  have empty : ∀ j, (b.clauses j).locals.arity = 0 := of_decide_eq_true (by lem_rfl)
  have off : ∀ j, Generation.guards (old false).terms δ (ρ j) (b.clauses j).premise = false :=
    of_decide_eq_true (by lem_rfl)
  intro h
  obtain ⟨j, η, yes, _⟩ := (b.guards_iff (old false).terms δ guards _ _).mp h
  have eq : η = ρ j := funext fun i => (i.cast (empty j)).elim0
  rw [eq, off] at yes
  cases yes

private theorem changes : ¬ specification evidence (old false) program.runtime := by
  intro good
  have eq : b.block.denotes (old false).terms δ = b.block.denotes w.runtime δ :=
    (frozen_iff evidence plain (old false).terms rfl rfl).mp good δ
  exact disabled (eq.symm ▸ fires)

private theorem recompute (x : Bool) : ∃! Y, specification evidence (old x) Y :=
  unique_table evidence (old x) rfl rfl plain

private theorem fails : ¬ Standard.Denotation.Whole.inputLaw freshReference meaning (evidence.installation step) := by
  intro ok
  have h := (Standard.Denotation.Whole.input_iff _).mp ok imported _ (permitted false)
  exact changes ((h.2 evidence rfl).1)

end OpenGuard

open Development.Target
open Standard.Denotation.Whole (Justified matched)
open CrossTarget.Scheduled (sites)

private def files := lem_files% [
  "rule.lem" => "indreln [P : bool -> bool -> bool witness type W; check chk;
  rows : input -> output -> list]
seed : forall x. x ==> P x false",
  "view.lem" => "import Rule
let saved = Rule.rows true
assert hit : Rule.P true false
assert miss : Rule.P false true"]

private def target (isa : Bool) : Surface.Target := if isa then .isabelle else .hol
private def link (isa : Bool) := files.standard (target isa) (by cases isa <;> lem_rfl)
private abbrev dev (isa : Bool) := (link isa).development
private theorem aligned (isa : Bool) : Justified alignment meaning (dev isa) pinned := by
  obtain ⟨x, h⟩ := (reader (link isa).prepared.ownsRelations).covers (dev isa) rfl (by cases isa <;> lem_rfl)
  exact matched x h

private theorem selected (isa : Bool) :
    (sites (dev isa).files).map (·.pub.values) = [["P", "chk", "rows", "seed_witness"]] ∧
      (dev isa).claims.map (fun q => (q.key, q.run)) = [(["View", "hit"], true), (["View", "miss"], false)] := by
  cases isa <;> constructor <;> lem_rfl

universe u v
variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} {c : Silmaril.Inst.Comorphism Core.institution B}

private def Result (E : EquationCompiler c) (isa : Bool) : Prop :=
  let b := dev isa
  ∃ X : B.Mod (c.sig b.world.frag),
    let N : Interpretation b.world.frag := c.mod _ X
    E.Solves b.files.extension X ∧
    (∀ a ∈ sites b.files, ∃ x : Reconstruction.Whole.Installation contract a.install.extension a.scope a.decl a.pub,
      meaning x (N.reduct a.suffix.hom)) ∧
    ∀ q ∈ b.claims, (B.I.obj (c.sig b.world.frag)).Sat X (c.sen _ q.obligation.sentence) ↔ q.key = ["View", "hit"]

private theorem result (E : EquationCompiler c) (expands : c.ModelExpansive) (isa : Bool) : Result E isa := by
  let b := dev isa
  obtain ⟨X, eqs, supply⟩ := E.runtime_exists b expands
  have same := (E.runtime_iff b X).mpr ⟨eqs, supply⟩
  let C := fixed (World.start (link isa).prepared.rules (link isa).prepared.types)
  let N : (Development.linked b pinned C).Model :=
    ⟨runtime b.world, (runtime_admitted _ _).mpr ⟨rfl, fun _ h => h.elim⟩⟩
  refine ⟨X, eqs, ?_, ?_⟩
  · intro a ha
    obtain ⟨x, _, hx⟩ := aligned isa a ha
    rw [same]
    exact ⟨x, hx C N⟩
  · intro q hq
    have lookup : (q.key, q.run) ∈ (dev isa).claims.map (fun z => (z.key, z.run)) := List.mem_map_of_mem hq
    rw [(selected isa).2] at lookup
    change (B.I.obj (c.sig b.world.frag)).Sat X (c.sen _ q.obligation.sentence) ↔ _
    refine ((c.ρ.app b.world.frag).sat X q.obligation.sentence).trans ?_
    change q.obligation.sentence.holds (c.mod _ X) ↔ _
    rw [same, concrete_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at lookup
    rcases lookup with ⟨key, run⟩ | ⟨key, run⟩ <;> simp [key, run]

private theorem hol4 (V : HOL4.FromLem.Family.Supply) : Result (Target.hol4 V) false :=
  result _ (HOL4.FromLem.Family.lower_modelExpansive V) false

private theorem isabelle : Result Target.isabelle true :=
  result _ ToIsabelle.modelExpansive true

run_elab do
  for n in [``batch, ``source_admitted, ``reference, ``fresh_iff, ``frozen_iff, ``frozen_of_map, ``generated_table, ``expansion, ``pinned_iff,
      ``OpenGuard.recompute, ``OpenGuard.fails, ``aligned, ``selected, ``hol4, ``isabelle] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end Silmaril.Logic.Lem.Indreln.Source.Coverage.Inputs.Tests
