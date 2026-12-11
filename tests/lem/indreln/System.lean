module

public import SystemParse
public import tests.lem.indreln.Transitions
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # The five original PPC System predicates in the final Isabelle world -/

@[expose] public section
namespace SystemRules
open Silmaril.Logic.Lem Elaboration Indreln.Source PPCRules
open scoped Shallow
set_option maxRecDepth 120000

def path := ["MachineDefSystem"]
def storage := (groups file)[0]?.get (by lem_rfl)
def step := (groups file)[1]?.get (by lem_rfl)
def messages := (groups file)[2]?.get (by lem_rfl)
def steps := (groups file)[3]?.get (by lem_rfl)
def labels := (groups file)[4]?.get (by lem_rfl)

theorem ordered : groups file = [storage, step, messages, steps, labels] := by lem_rfl

theorem predicates : (groups file).map Group.names =
    [["ssmachine_multitrans"], ["system_trans"], ["system_trans_label"],
     ["system_multitrans"], ["system_label_trans"]] := by lem_rfl

theorem clauses : (groups file).map Group.labels = [
    ["trans", "compose"], ["system"], ["system"], ["trans", "compose"],
    ["fetch", "commit_write", "commit_barrier", "commit_read", "commit_reg_or_branch",
     "read_reserve_from_storage_subsystem", "read_from_storage_subsystem", "write_forward_to_read",
     "write_propagate_to_thread", "write_propagate_between_coherence", "barrier_propagate_to_thread",
     "barrier_propagate_before_end_to_thread", "acknowledge_sync", "partial_coherence_commit",
     "write_reaching_coherence_point", "register_read_previous", "register_read_initial",
     "partial_evaluate", "restart_instruction_instance", "abort_instruction_instance"]] := by lem_rfl

theorem arities : (groups file).map Group.arities =
    [[5, 5], [3], [4], [3, 3], List.replicate 20 4] := by lem_rfl

theorem plain : (groups file).map (fun g => generates g.members) = List.replicate 5 false := by lem_rfl

theorem storage_profile : storage.transCompose := of_decide_eq_true (by lem_rfl)
theorem steps_profile : steps.transCompose := of_decide_eq_true (by lem_rfl)

theorem step_tests : GuardsOnly step.members step.rules :=
  ((checkGuardsOnly step.members step.rules).toOption.get (by lem_rfl)).down
theorem message_tests : GuardsOnly messages.members messages.rules :=
  ((checkGuardsOnly messages.members messages.rules).toOption.get (by lem_rfl)).down
theorem label_tests : GuardsOnly labels.members labels.rules :=
  ((checkGuardsOnly labels.members labels.rules).toOption.get (by lem_rfl)).down

theorem typed_from_source {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    (present : (file.filename, file.source) ∈ ss) :
    ∀ g ∈ [storage, step, messages, steps, labels],
      Nonempty (Syntax.Group (configured p paths) d.development.world path g.members g.rules) :=
  fun g hg => typed (file := file) (name := "MachineDefSystem") (g := g)
    lists d parsed.parse present (by lem_rfl) (ordered.symm ▸ hg)

/-- The two multi-step predicates use nonempty paths of original
clause instances. The other three use an enabled clause directly. -/
theorem from_source {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    (present : (file.filename, file.source) ∈ ss) :
    let v := d.development.world
    Paths v path storage ∧ Enabled v path step.members step.rules ∧
      Enabled v path messages.members messages.rules ∧ Paths v path steps ∧
      Enabled v path labels.members labels.rules := by
  have get (g : Group) (hg : g ∈ [storage, step, messages, steps, labels]) :
      Adapter.Realized d.development.world path g.members g.rules :=
    (typed_from_source lists d present g hg).elim fun x => x.realized
  exact ⟨PPCRules.paths (get storage (by simp)) storage_profile,
    enabled (get step (by simp)) step_tests, enabled (get messages (by simp)) message_tests,
    PPCRules.paths (get steps (by simp)) steps_profile, enabled (get labels (by simp)) label_tests⟩

/-! ## The premises and heads used by the path law -/

def operands? (g : Group) := do
  let first ← g.rules[0]?
  let next ← g.rules[1]?
  let (base, recCall) ← both? next.premise.val
  return [← call? first.premise, ← call? base, ← call? recCall]

theorem system_steps : operands? steps = some [
    ("system_trans", [["s"], ["program"], ["s'"]]),
    ("system_trans", [["s"], ["program"], ["s'"]]),
    ("system_multitrans", [["s'"], ["program"], ["s''"]])] ∧
    steps.rules.map (fun r => pathsOf r.args) =
      [some [["s"], ["program"], ["s'"]], some [["s"], ["program"], ["s''"]]] :=
  ⟨by lem_rfl, by lem_rfl⟩

theorem storage_steps : operands? storage = some [
    ("ssmachine_trans", [["m"], ["s"], ["reqs"], ["resps"], ["l"], ["s'"]]),
    ("ssmachine_trans", [["m"], ["s"], ["reqs"], ["resps"], ["l"], ["s'"]]),
    ("ssmachine_multitrans", [["m"], ["s'"], ["reqs'"], ["resps'"], ["s''"]])] := by lem_rfl

def union? (e : Surface.Expr) : Option (List Key) := do
  let .paren ⟨_, .binop l op r⟩ := e.val | none
  guard (op.val == "union")
  pathsOf [l, r]

def compose := storage.rules[1]?.get (by lem_rfl)

theorem accumulation : compose.args.map union? =
    [none, none, some [["reqs"], ["reqs'"]], some [["resps"], ["resps'"]], none] ∧
    (messages.rules[0]?.bind fun r => r.args[2]?.bind union?) = some [["reqs"], ["resps"]] :=
  ⟨by lem_rfl, by lem_rfl⟩

def read? (k : Nat) := do
  let r ← labels.rules[k]?
  let (_, call) ← both? r.premise.val
  let ⟨("thread_trans", args), _⟩ ← spine 256 call | none
  return (← call? (← args[5]?), ← call? (← r.args[2]?))

/-- Reserve and ordinary reads require different Thread labels but
produce the same outer System label. -/
theorem read_labels : [5, 6].map read? = [
    some (("T_Satisfy_read_reserve", [["i"], ["r"], ["w"]]),
      ("Read_from_storage_subsystem", [["tid"], ["i"], ["w"]])),
    some (("T_Satisfy_read_from_storage", [["i"], ["r"], ["w"]]),
      ("Read_from_storage_subsystem", [["tid"], ["i"], ["w"]]))] := by lem_rfl

theorem no_hidden_compose {E w s} :
    ¬ Nonempty (Linked E w s storage.members [storage.rules[0]?.get (by lem_rfl), hide compose]) :=
  hidden (List.mem_cons_of_mem _ List.mem_cons_self)

run_elab do
  for n in [``parsed.parse, ``ordered, ``predicates, ``clauses, ``arities, ``plain, ``typed_from_source, ``from_source,
      ``PPCRules.source_paths, ``system_steps, ``storage_steps, ``accumulation, ``read_labels, ``no_hidden_compose] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end SystemRules
