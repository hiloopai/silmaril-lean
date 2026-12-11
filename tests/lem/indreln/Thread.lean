module

public import ThreadParse
public import tests.lem.indreln.Transitions
public import tests.lem.indreln.Acknowledge
import all Silmaril.Logic.Lem.Shallow.Standard
meta import Lean.Util.CollectAxioms

/-! # The original PPC Thread predicate in the final Isabelle world -/

@[expose] public section
namespace ThreadRules
open Silmaril.Logic.Lem Elaboration Indreln.Source PPCRules
open scoped Shallow
set_option maxRecDepth 200000

def path := ["MachineDefThreadSubsystem"]
def thread := (groups file)[0]?.get (by lem_rfl)

theorem ordered : groups file = [thread] ∧ thread.names = ["thread_trans"] :=
  ⟨by lem_rfl, by lem_rfl⟩

theorem clauses : thread.labels = [
    "fetch", "commit", "accept_sync_barrier_ack", "memory_read_storage", "memory_read_forward",
    "memory_read_reserve_storage", "register_read_prev", "initial_register_read",
    "partial_evaluate", "restart", "abort"] := by lem_rfl

theorem arities : thread.arities = List.replicate 11 7 := by lem_rfl
theorem plain : generates thread.members = false := by lem_rfl

theorem tests : GuardsOnly thread.members thread.rules :=
  ((checkGuardsOnly thread.members thread.rules).toOption.get (by lem_rfl)).down

theorem typed_from_source {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    (present : (file.filename, file.source) ∈ ss) :
    Nonempty (Syntax.Group (configured p paths) d.development.world path thread.members thread.rules) :=
  typed (file := file) (name := "MachineDefThreadSubsystem") (g := thread)
    lists d parsed.parse present (by lem_rfl) (ordered.1.symm ▸ List.mem_cons_self)

theorem from_source {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    (present : (file.filename, file.source) ∈ ss) :
    Enabled d.development.world path thread.members thread.rules :=
  (typed_from_source lists d present).elim fun g => enabled g.realized tests

/-! ## Message sets and the different read guards -/

def display? (e : Surface.Expr) := match e.val with
  | .set xs => xs.mapM call?
  | _ => none

def messages? (r : Surface.Rule) := do
  return (← display? (← r.args[3]?), ← display? (← r.args[4]?))

def readMessages := ([("Rreq", [["r"]])], [("Rresp", [["rr"]])])

/-- Commit alone uses expressions other than displays in these slots. -/
theorem messages : thread.rules.map messages? = [
    some ([], []), none, some ([], [("Back", [["br"]])]), some readMessages,
    some ([], []), some readMessages, some ([], []), some ([], []), some ([], []),
    some ([], []), some ([], [])] := by lem_rfl

/-- Each incoming and outgoing display in a Thread conclusion retains
its sugar interpretation in the same context as the checked premise. -/
theorem message_meaning (p : Standard.Prepared .isabelle) {paths} (lists : "library/list_extra.lem" ∈ paths)
    {w : World} {s : Scope} (b : Linked (Adapter.environment s) w s thread.members thread.rules)
    (hr : w.rules = some (configured p paths)) (k : Fin thread.rules.length) :
    DisplayMeaning p b k :=
  display_meaning p b hr (sugar p lists) k

def unionNames : Surface.ExprNode → Option (List String)
  | .paren ⟨_, e⟩ => unionNames e
  | .ident ⟨x, []⟩ => some [x.val]
  | .binop ⟨_, l⟩ op ⟨_, r⟩ => do
    guard (op.val == "union")
    return (← unionNames l) ++ (← unionNames r)
  | _ => none

def commit := thread.rules[1]?.get (by lem_rfl)

theorem commit_messages : (commit.args[3]?.bind fun e => unionNames e.val) =
    some ["wreqs", "breqs", "wcreqs"] ∧
    (commit.args[4]?.bind fun e => pathsOf [e]) = some [["ssresps"]] :=
  ⟨by lem_rfl, by lem_rfl⟩

def request? : Surface.ExprNode → Option (String × List Key)
  | .paren ⟨_, e⟩ => request? e
  | .binop l op r => do
    guard (op.val == "=" && (← pathsOf [l]) == [["r"]])
    call? r
  | _ => none

def read? (k : Nat) := do
  let r ← thread.rules[k]?
  let (eq, candidate) ← both? r.premise.val
  return (← request? eq.val, ← call? candidate, ← call? (← r.args[5]?), ← call? (← r.args[6]?))

def readShape (request candidate : String) :=
  ((request, [["t", "thread"], ["i", "instance_ioid"], ["i", "behaviour"],
              ["i", "writes_lower_bound"], ["i", "writes_upper_bound"]]),
   (candidate, [["m"], ["t"], ["i"], ["r", "r_addr"]]),
   ("T_Satisfy_read_from_storage", [["i"], ["r"], ["rr", "rr_write"]]),
   ("memory_read_action", [["m"], ["t"], ["i"], ["r"], ["rr", "rr_write"], ["ist"]]))

/-- Both conclusions use the ordinary label. The reserve constructor in
the Thread comment is absent from the located expression. -/
theorem read_clauses : [3, 5].map read? = [
    some (readShape "read_request_of" "memory_read_storage_cand"),
    some (readShape "read_reserve_request_of" "memory_read_reserve_storage_cand")] := by lem_rfl

/-! ## Acknowledgement and a negative premise -/

def ackIndex : Fin thread.rules.length := ⟨2, of_decide_eq_true (by lem_rfl)⟩
def ack := thread.rules.get ackIndex

theorem acknowledgement : localNames ack = ["m", "program", "t", "br", "ist"] ∧
    call? ack.premise = some ("accept_sync_barrier_ack_cand", [["t"], ["br"]]) ∧
    ack.args[5]?.bind call? = some ("T_Accept_sync_ack", [["br"]]) ∧
    ack.args[6]?.bind call? = some ("accept_sync_barrier_ack_action", [["m"], ["t"], ["br"], ["ist"]]) :=
  ⟨by lem_rfl, by lem_rfl, by lem_rfl, by lem_rfl⟩

/-- Successful comparison of the actual saved body and the typed
guard certifies every instance of this specific source clause. -/
def acknowledgement? {w s} (b : Linked (Adapter.environment s) w s thread.members thread.rules) :
    Option (PLift (Acknowledge.Accepted b ackIndex)) :=
  Acknowledge.check? b ackIndex

/-- In the final model the checked acknowledgement yields a finite
source derivation for every assignment, including the actual action. -/
theorem ack_derives {r v} (g : Syntax.Group r v path thread.members thread.rules)
    (checked : (acknowledgement? g.linked).isSome) (δ : Core.TyEnv g.linked.ps.length) :
    letI := g.world.types
    ∀ ρ, Silmaril.Semantics.SOS.Derives (g.instances δ)
      ((g.linked.clauses ackIndex).head.fact g.world.runtime δ ρ) := by
  let _ := g.world.types
  intro ρ
  exact (g.accepts_iff δ _ _).mp (((acknowledgement? g.linked).get checked).down _ g.model δ ρ)

theorem no_hidden_commit {E w s} :
    ¬ Nonempty (Linked E w s thread.members
      (thread.rules[0]?.get (by lem_rfl) :: hide commit :: thread.rules.drop 2)) :=
  hidden (List.mem_cons_of_mem _ List.mem_cons_self)

run_elab do
  for n in [``parsed.parse, ``ordered, ``clauses, ``arities, ``plain, ``from_source,
      ``messages, ``message_meaning, ``commit_messages, ``read_clauses, ``acknowledgement,
      ``typed_from_source, ``ack_derives, ``acknowledgement?, ``no_hidden_commit] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end ThreadRules
