module

public import StorageParse
public import tests.lem.standard.Supplements
public import Silmaril.Logic.Lem.Standard.Thms
public import Silmaril.Logic.Lem.Pattern.Partial.Standard
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Signatures.Thms
public import Silmaril.Logic.Lem.Library.Lists.Unfoldr.Adapter
public import Silmaril.Logic.Lem.Datatype.Adapter.Standard.Thms
import all Silmaril.Logic.Lem.Shallow.Standard
import all Silmaril.Logic.Lem.Datatype.Adapter.Expression.Paths
meta import Lean.Util.CollectAxioms

/-! # The original PPC transition predicate

`storage.py` produces `StorageParse` using the shared staged lexer and
parser. The whole source and every span are checked before this module
uses the declaration. Importing clients may follow Storage.
-/

@[expose] public section
namespace StorageRules
open Silmaril.Logic.Lem Indreln.Source Elaboration
open scoped Shallow
set_option maxRecDepth 120000

/-! ## Standard and the three supplements -/

section
open Core Indreln

def policy (p : Standard.Prepared .isabelle) : Rules :=
  let q := (Library.Lists.Unfoldr.rules .isabelle).union p.rules rfl
  (Pattern.Partial.rules p.patterns q).union (Unavailable.Signatures.rules .isabelle ["MachineDefTypes"]) rfl

/-- The policy used in the original import closure, with its list
supplement, point completion and type-only signatures. -/
def configured (p : Standard.Prepared .isabelle) (paths : List String) : Rules :=
  let add := Tests.Supplements.extras .isabelle paths
  let cfg := Tests.Supplements.setup add Tests.Supplements.guarded .isabelle p
  let i := cfg.incl.trans (Pattern.Partial.component cfg.prepared.patterns cfg.rules cfg.prepared.types)
  (Pattern.Partial.rules cfg.prepared.patterns cfg.rules).union
    (Unavailable.Signatures.rules .isabelle ["MachineDefTypes"]) i.rules.1.symm

theorem configured_eq (p : Standard.Prepared .isabelle) {paths : List String}
    (lists : "library/list_extra.lem" ∈ paths) : configured p paths = policy p := by
  have h : (Tests.Supplements.extras .isabelle paths).contains "unfoldr" := by
    simp [Tests.Supplements.extras, lists]
  unfold configured
  simp only [Tests.Supplements.setup, h, ↓reduceIte]
  rfl

private theorem partialOwn {p q} (h : Source.Adapter.OwnsRelations q) :
    Source.Adapter.OwnsRelations (Pattern.Partial.rules p q) := h

theorem owns (p : Standard.Prepared .isabelle) : Source.Adapter.OwnsRelations (policy p) := by
  have hu : Source.Adapter.OwnsRelations (Library.Lists.Unfoldr.rules .isabelle) := by
    intro w s span ts rs rules pub v _ h
    cases h with
    | inl h => exact (Bool.false_ne_true h.2.1).elim
    | inr h => exact h.choose_spec.elim
  have ht : Source.Adapter.OwnsRelations (Unavailable.Signatures.rules .isabelle ["MachineDefTypes"]) := by
    intro w s span ts rs rules pub v _ h
    cases h with
    | inl h => cases h.1
    | inr h => exact h.choose_spec.elim
  have hm : Source.Adapter.OwnsRelations
      (Pattern.Partial.rules p.patterns ((Library.Lists.Unfoldr.rules .isabelle).union p.rules rfl)) :=
    partialOwn (hu.union p.ownsRelations rfl)
  unfold policy; exact hm.union ht rfl

/-- A canonical final predicate and the exact graph of its truth set.
Earlier terms are interpreted by the preserved runtime. -/
def Enabled (v : World) (path : Key) (rs : List Surface.Relation) (rules : List Surface.Rule) : Prop :=
  ∃ (w : World) (s : Scope) (b : Source.Linked (Source.Adapter.environment s) w s rs rules)
    (e : v.types = w.types) (f : Hom (w.frag.sum (Source.Adapter.fragment b)) v.frag),
    s.path = path ∧
    letI := w.types
    let Y := (v.frame.runtimeAt e).reduct (Hom.right.comp f)
    (v.frame.runtimeAt e).reduct (Hom.left.comp f) = w.runtime ∧
    (∀ i, v.lookup (s.key (Source.memberNames rs i)) =
      some (Entry.map (Hom.right.comp f) ⟨_, .rel i⟩)) ∧
    ∀ δ (i : Fin rs.length) (xs : Args w.types b.sig δ i),
      Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ ∃ k ρ,
        Generation.guards w.runtime δ ρ (b.clauses k).premise = true ∧
        (b.clauses k).head.fact w.runtime δ ρ = ⟨i, xs⟩

theorem enabled {v path rs rules} (real : Source.Adapter.Realized v path rs rules)
    (no : GuardsOnly rs rules) : Enabled v path rs rules := by
  obtain ⟨w, s, b, hp, ha, e, f, hold, hi, hk⟩ := real
  exact ⟨w, s, b, e, f, hp, hold, fun i => hk ⟨_, .rel i⟩, hi.guards_iff no⟩

end

/-! ## Clause order and membership -/

def decl : Surface.Decl := file.decls.getLast?.get (by lem_rfl)
def site? := match decl.val with
  | .relations ts rs rules => some (ts, rs, rules)
  | _ => none
def site := site?.get (by lem_rfl)
def members := site.2.1
def rules := site.2.2
def path := ["MachineDefStorageSubsystem"]
def labels := ["accept_write_request", "accept_wcond_success", "accept_wcond_failure",
  "coherence_commitment", "write_propagate", "write_propagate_between_coherence",
  "write_reaching_coherence_point", "send_read_response", "accept_local_barrier",
  "barrier_propagate", "barrier_propagate_intermediate", "acknowledge_sync_barrier"]

theorem predicate_name : members.map (·.name.val) = ["ssmachine_trans"] := by lem_rfl
theorem ordered : rules.map (·.name.val) = labels := by lem_rfl
theorem arities : rules.map (·.args.length) = List.replicate 12 6 := by lem_rfl
theorem plain : generates members = false := by lem_rfl
theorem guards_only : GuardsOnly members rules :=
  ((checkGuardsOnly members rules).toOption.get (by lem_rfl)).down

private theorem occurs {ds : List Surface.Decl} (h : decl ∈ ds) :
    Occurs decl.val path ds path := by
  induction h with
  | head => exact .head
  | tail _ _ ih => exact .tail ih

theorem active {inputs} (present : file ∈ inputs) :
    InSources inputs path (.relations site.1 members rules) := by
  have last : file.decls.getLast? = some decl := by lem_rfl
  have shape : decl.val = .relations site.1 members rules := by lem_rfl
  exact ⟨file, present, "MachineDefStorageSubsystem", by lem_rfl,
    shape ▸ occurs (List.mem_of_getLast? last)⟩

theorem installed {r : Rules} {T fs} (h : r.target = .isabelle)
    (own : Adapter.OwnsRelations r) (d : DevelopmentWith r T fs) (present : file ∈ fs) :
    Adapter.Realized d.world path members rules := by
  have on : selected r.target site.1 := by rw [h]; lem_rfl
  exact Adapter.source_relations own d (active present) on

/-- The only input is a checked development under the Storage
policy containing the intact, identified file. -/
theorem storage_iff {p : Standard.Prepared .isabelle} {T fs}
    (d : DevelopmentWith (policy p) T fs) (present : file ∈ fs) :
    Enabled d.world path members rules :=
  enabled (installed rfl (owns p) d present) guards_only

/-! ## From supplied texts to the final symbol -/

section
variable {src : String × String} {f : Surface.File}

private theorem contains_file {ss inputs} (hs : src ∈ ss) (hf : Surface.parseFileNamed src.1 src.2 = .ok f)
    (h : parseSources ss = .ok inputs) : f ∈ inputs := by
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hs
  obtain ⟨n, t⟩ := src
  rw [parseSources, List.mapM_append, List.mapM_cons, ← parseSources.eq_1, ← parseSources.eq_1] at h
  dsimp only at h hf
  rw [hf] at h
  cases hl : parseSources l <;> cases hr : parseSources r <;> rw [hl, hr] at h
  all_goals cases h
  simp

/-- For the original named text wherever it occurs in a checked development. -/
theorem from_source {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    (hsrc : (file.filename, file.source) ∈ ss) :
    Enabled d.development.world path members rules := by
  generalize hr : configured p paths = r at d
  rw [configured_eq p lists] at hr
  cases hr
  exact storage_iff d.development (contains_file hsrc parsed.parse d.parsed)

end

/-! ## Record and set interpretations -/

section
open Core

variable (p : Standard.Prepared .isabelle)

private theorem sugar : Sugar.Adapter.Governed p.sugar (policy p) := by
  intro f ns ps ls Γ node only a t
  obtain ⟨he, hs⟩ := p.governsSugar f ns ps ls Γ node only a t
  constructor
  · rintro ((u | h) | v)
    · exact u
    · exact he h
    · exact v
  · rintro cs (((u | h) | ⟨src, rows, rfl, _⟩) | v)
    · exact u.elim
    · exact hs cs h
    · exact (Bool.false_ne_true only).elim
    · exact v.elim

private theorem records : Datatype.Adapter.GovernsRecords p.groups (policy p) := by
  intro f ns ps ls Γ node shape a t
  obtain ⟨he, hs⟩ := Datatype.Adapter.GovernsRecords.standard p f ns ps ls Γ node shape a t
  constructor
  · rintro ((u | h) | v)
    · exact u
    · exact he h
    · exact v
  · rintro cs (((u | h) | ⟨src, rows, rfl, _⟩) | v)
    · exact u.elim
    · exact hs cs h
    · cases shape with | select h => cases h
    · exact v.elim

variable {w : World} (hr : w.rules = some (policy p)) {ns : Namespace} {ps ls : List String}
    {Γ : Ctx ps.length ls.length} {a : Ty ps.length} {t : Term w.frag Γ a}

include hr
/-- Includes every top-level argument justified by ExpressionLinks.lowers and
every lowered subexpression, under the actual policy of the preceding world. -/
theorem sets {xs} (h : Lowers w ns ps ls Γ (.set xs) a t.erase) :
    Sugar.Adapter.Origin p.sugar w ns ps ls Γ (.set xs) a t.erase :=
  Sugar.Adapter.origin_of_governed (sugar p) h hr rfl

theorem field {node} (h : Lowers w ns ps ls Γ node a t.erase)
    (sel : Datatype.Adapter.Selection ns ls node) :
    Datatype.Adapter.FieldValue p.groups w ns node t :=
  (records p).select hr sel h

end

/-! ## Incoming and outgoing messages -/

section
/-- The argument positions are zero-based. Missing arguments and
expressions other than set displays have no count. -/
def count (r : Surface.Rule) (pos : Nat) : Option Nat := do
  let e ← r.args[pos]?
  let .set xs := e.val | none
  some xs.length

def sizes : List (Nat × Nat) :=
  [(1, 1), (1, 1), (1, 1), (0, 0), (0, 0), (0, 0),
   (0, 0), (1, 1), (1, 0), (0, 0), (0, 0), (0, 1)]

theorem message_sets :
    rules.map (fun r => (count r 2, count r 3)) = sizes.map (fun n => (some n.1, some n.2)) := by
  lem_rfl

/-- Read a singleton whose element is an applied message constructor. -/
def message? (k pos : Nat) : Option (Key × Surface.ExprNode) := do
  let clause ← rules[k]?
  let e ← clause.args[pos]?
  let .set [x] := e.val | none
  let .app f v := x.val | none
  let .ident q := f.val | none
  return (components q, v.val)

def localMessage? (k pos : Nat) : Option (Key × Key) := do
  let (f, .ident v) ← message? k pos | none
  return (f, components v)

theorem write_messages :
    localMessage? 0 2 = some (["Wreq"], ["w"]) ∧
    localMessage? 0 3 = some (["Coherence_last"], ["ws"]) := by
  constructor <;> lem_rfl

theorem conditional_responses :
    message? 1 3 = some (["WCresp"], .lit (.bool true)) ∧
    message? 2 3 = some (["WCresp"], .lit (.bool false)) := by
  constructor <;> lem_rfl

theorem first_names : rules.head?.map localNames = some ["m", "s", "w", "ws"] := by lem_rfl

variable (p : Standard.Prepared .isabelle) {w : World} {s : Scope}
  (b : Linked (Adapter.environment s) w s members rules) (hr : w.rules = some (policy p))
  (k : Fin rules.length)

include hr
/-- For each clause, the ordered context is shared with the premise.
Every display in the conclusion has a Standard source interpretation
for the corresponding typed argument of the very same clause. -/
theorem message_meaning :
    let r := rules.get k
    let c := context (Adapter.environment s) w s members b.ps b.sig
    ∃ Γ premise a, b.clauses k = ⟨r.name.val, ⟨(localNames r).length, Γ⟩, premise, a⟩ ∧
      LocalScope c (localNames r) ∧ PremiseLinks c (localNames r) Γ r.premise.val premise ∧
      ∃ h : r.args.length = (b.sig a.rel).arity,
        ∀ j xs, (r.args.get (j.cast h.symm)).val = .set xs →
          Sugar.Adapter.Origin p.sugar w s.visible b.ps (localNames r) Γ
            (.set xs) ((b.sig a.rel).types j) (a.args j).erase := by
  obtain ⟨Γ, prem, a, eq, hs, _, hp, _, ar, args⟩ := (b.links k).scoped
  refine ⟨Γ, prem, a, eq, hs, hp, ar, fun j xs shape => ?_⟩
  have low := (args j).lowers
  rw [shape] at low
  exact sets p hr low

end

/-! ## The first guard -/

def write := rules.head?.get (by lem_rfl)

/-- Extract only the actual second conjunct, with the original
binder, operator, function and arguments. -/
def thread? : Option Surface.Path := do
  let .binop _ op r := write.premise.val | none
  let .paren rhs := r.val | none
  let .binop l eq app := rhs.val | none
  let .ident ws := l.val | none
  let .app pr fld := app.val | none
  let .app f q := pr.val | none
  let .ident fn := f.val | none
  let .ident s := q.val | none
  let .ident name := fld.val | none
  guard (op.val == "&&" && eq.val == "=" && components ws == ["ws"] &&
    components fn == ["coherence_lasts"] && components s == ["s"])
  return name

def thread := thread?.get (by lem_rfl)

theorem receiver : components thread = ["w", "w_thread"] := by lem_rfl

theorem first_projection (ns : Namespace) :
    Datatype.Adapter.Selection ns (localNames write) (.ident thread) := by
  apply Datatype.Adapter.Selection.path (q := ⟨thread.root, []⟩)
    (r := ⟨thread.rest.head?.get (by lem_rfl), []⟩)
  exact .here (by lem_rfl)

theorem write_projection (p : Standard.Prepared .isabelle) {w : World}
    (hr : w.rules = some (policy p)) {ns : Namespace} {ps : List String}
    {Γ : Core.Ctx ps.length (localNames write).length} {a : Core.Ty ps.length}
    {t : Core.Term w.frag Γ a}
    (h : Lowers w ns ps (localNames write) Γ (.ident thread) a t.erase) :
    Datatype.Adapter.FieldValue p.groups w ns (.ident thread) t :=
  field p hr h (first_projection ns)

/-! ## A recursive call under equality -/

/-- An AST mutation places the actual first conclusion under equality
in its own premise. No changes to any binder or to the six arguments. -/
def applyMore (c x : Surface.Expr) : Surface.Expr := ⟨c.span, .app c x⟩

def selfCall : Surface.Expr :=
  write.args.foldl applyMore ⟨write.relation.span, .ident ⟨write.relation, []⟩⟩

def changed : Surface.Rule :=
  let pos := write.premise.span
  {write with premise := ⟨pos, .binop selfCall ⟨pos, "="⟩ ⟨pos, .lit (.bool true)⟩⟩}

private theorem applyMore_ref (name : String) {a : Surface.Expr} (h : Refers name a.val)
    (xs : List Surface.Expr) : Refers name (xs.foldl applyMore a).val := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (a := applyMore a x) (.fn h)

private theorem forbidden {m} (names : Fin m → String) (arity : Fin m → Nat)
    {l r : Surface.Expr} {op : Surface.Name} (he : op.val ≠ "&&")
    {name} (href : Refers name l.val) (hm : name ∈ List.ofFn names) :
    ¬Positive names arity (.binop l op r) := by
  intro h; cases h with
  | test ok => exact ok.excludes (.binop (.fn (.arg href))) hm
  | call sp _ => cases sp
  | both e _ _ => exact he e

/-- No reader, earlier interpretation, or inferred type assignments can
make the altered group a positively linked source block. -/
theorem no_link {E w s} : ¬ Nonempty (Linked E w s members (changed :: rules.tail)) := by
  rintro ⟨b⟩
  have name : write.relation.val = "ssmachine_trans" := by lem_rfl
  have labels : List.ofFn (memberNames members) = ["ssmachine_trans"] := by lem_rfl
  have hm : write.relation.val ∈ List.ofFn (memberNames members) := by
    rw [labels, name]; exact List.mem_cons_self
  have href : Refers write.relation.val selfCall.val := by
    exact applyMore_ref _ (.ident (p := ⟨write.relation, []⟩) rfl) write.args
  exact forbidden _ _ (by decide +kernel) href hm
    (b.source_positive changed List.mem_cons_self).2

run_elab do
  for n in [``parsed.parse, ``predicate_name, ``ordered, ``arities, ``plain, ``guards_only, ``from_source,
      ``message_sets, ``write_messages, ``conditional_responses, ``message_meaning,
      ``first_names, ``receiver, ``write_projection, ``no_link] do
    for ax in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{n} depends on {ax}"

end StorageRules
