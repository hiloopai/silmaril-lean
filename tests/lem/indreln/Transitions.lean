module

public import tests.lem.indreln.PPC
public import Silmaril.Logic.Lem.Indreln.Source.Linear.Thms
public import Silmaril.Logic.Lem.Recursion.Spine.Search.Adapter

/-! # Reading PPC relation groups from the supplemented Isabelle link -/

@[expose] public section
namespace PPCRules
open Silmaril.Logic.Lem Core Elaboration Indreln Indreln.Source

def configured (p : Standard.Prepared .isabelle) (paths : List String) : Rules :=
  let add := Tests.Supplements.extras .isabelle paths
  let cfg := Tests.Supplements.setup add Tests.Supplements.guarded .isabelle p
  let i := cfg.incl.trans (Pattern.Partial.component cfg.prepared.patterns cfg.rules cfg.prepared.types)
  let q := (Recursion.Spine.Search.rules cfg.prepared.patterns .isabelle).union
    (Pattern.Partial.rules cfg.prepared.patterns cfg.rules) i.rules.1
  q.union (Unavailable.Signatures.rules .isabelle ["MachineDefTypes"]) rfl

theorem owns (p : Standard.Prepared .isabelle) {paths : List String}
    (lists : "library/list_extra.lem" ∈ paths) : Source.Adapter.OwnsRelations (configured p paths) := by
  have inUse : (Tests.Supplements.extras .isabelle paths).contains "unfoldr" := by
    simp [Tests.Supplements.extras, lists]
  have search : Source.Adapter.OwnsRelations (Recursion.Spine.Search.rules p.patterns .isabelle) := by
    intro w s span ts rs rules pub v _ h
    cases h with
    | inl h => exact h.elim
    | inr h => cases h.choose_spec
  unfold configured
  simp only [Tests.Supplements.setup, inUse, ↓reduceIte]
  exact (search.union (partial_owns p) rfl).union types_owns rfl

theorem sugar (p : Standard.Prepared .isabelle) {paths} (lists : "library/list_extra.lem" ∈ paths) :
    Sugar.Adapter.Governed p.sugar (configured p paths) := by
  have inUse : (Tests.Supplements.extras .isabelle paths).contains "unfoldr" := by
    simp [Tests.Supplements.extras, lists]
  unfold configured
  simp only [Tests.Supplements.setup, inUse, ↓reduceIte]
  intro f ns ps ls Γ node only a t
  obtain ⟨he, hs⟩ := p.governsSugar f ns ps ls Γ node only a t
  constructor
  · rintro ((z | u | h) | v)
    · exact z
    · exact u
    · exact he h
    · exact v
  · rintro cs ((z | (u | h) | ⟨src, rows, rfl, _⟩) | v)
    · exact z.elim
    · exact u.elim
    · exact hs cs h
    · exact (Bool.false_ne_true only).elim
    · exact v.elim

structure Group where
  members : List Surface.Relation
  rules : List Surface.Rule
  deriving Inhabited

def group? (d : Surface.Decl) : Option Group :=
  match d.val with
  | .relations ts rs rules => if selected .isabelle ts then some ⟨rs, rules⟩ else none
  | _ => none

def groups (file : Surface.File) := file.decls.filterMap group?

def Group.names (g : Group) := g.members.map (·.name.val)
def Group.labels (g : Group) := g.rules.map (·.name.val)
def Group.arities (g : Group) := g.rules.map (·.args.length)

theorem typed {p : Standard.Prepared .isabelle} {T ss paths}
    (lists : "library/list_extra.lem" ∈ paths)
    (d : SourceDevelopmentWith (configured p paths) T ss)
    {file : Surface.File} (parse : Surface.parseFileNamed file.filename file.source = .ok file)
    (present : (file.filename, file.source) ∈ ss) {name} (hn : moduleName file = some name)
    {g : Group} (hg : g ∈ groups file) :
    Nonempty (Source.Syntax.Group (configured p paths) d.development.world [name] g.members g.rules) := by
  obtain ⟨decl, hd, hs⟩ := List.mem_filterMap.mp hg
  unfold group? at hs
  split at hs
  · rename_i ts rs rules he
    split at hs
    · rename_i on
      cases hs
      exact Source.Syntax.source_relations (owns p lists) d.development
        ⟨file, contains_file present parse d.parsed, name, hn, he ▸ occurs hd⟩ on
    · cases hs
  · cases hs

/-- The source conclusion is placed in an unreachable arm of its own premise. -/
def hide (r : Surface.Rule) : Surface.Rule :=
  let self := r.args.foldl (fun f x => ⟨f.span, .app f x⟩)
    (⟨r.relation.span, .ident ⟨r.relation, []⟩⟩ : Surface.Expr)
  let pos := r.premise.span
  {r with premise := ⟨pos, .ite ⟨pos, .lit (.bool false)⟩ self r.premise⟩}

private theorem refers {a : Surface.Expr} {name} (h : Refers name a.val) (xs : List Surface.Expr) :
    Refers name (xs.foldl (fun f x => ⟨f.span, .app f x⟩) a).val := by
  induction xs generalizing a with
  | nil => exact h
  | cons x xs ih => exact ih (a := ⟨a.span, .app a x⟩) (.fn h)

theorem hidden {E w s rs rules r} (mem : hide r ∈ rules) :
    ¬ Nonempty (Linked E w s rs rules) := by
  rintro ⟨b⟩
  obtain ⟨⟨i, hi, _⟩, hp⟩ := b.source_positive (hide r) mem
  have hm : r.relation.val ∈ List.ofFn (memberNames rs) := List.mem_ofFn.mpr ⟨i, hi.symm⟩
  cases hp with
  | test ok =>
    have hr : Refers r.relation.val (hide r).premise.val :=
      .ite (List.mem_cons_of_mem _ List.mem_cons_self) (refers (.ident (p := ⟨r.relation, []⟩) rfl) r.args)
    exact ok.excludes hr hm
  | call sp _ => cases sp

/-- A two-clause group, with the order and names used in System. -/
def Group.transCompose (g : Group) : Prop :=
  g.labels = ["trans", "compose"] ∧ ∀ k : Fin g.rules.length,
    let r := g.rules.get k
    let n := callCount (List.ofFn (memberNames g.members)) r.premise.val
    (r.name.val = "trans" ∧ n = 0) ∨ (r.name.val = "compose" ∧ n = 1)

instance (g : Group) : Decidable g.transCompose := by unfold Group.transCompose; infer_instance

section
variable {g : Group} {w : World} {s : Scope}
  (b : Linked (Source.Adapter.environment s) w s g.members g.rules) (δ : TyEnv b.ps.length)

/-- Include the original label in the description of an enabled clause instance. -/
def named (label : String) (children : List (Fact w.types b.sig δ)) (head : Fact w.types b.sig δ) : Prop :=
  ∃ k ρ, (g.rules.get k).name.val = label ∧ Generation.guards w.runtime δ ρ (b.clauses k).premise = true ∧
    (Generation.calls (b.clauses k).premise).map (fun a => a.fact w.runtime δ ρ) = children ∧
    (b.clauses k).head.fact w.runtime δ ρ = head

private theorem produces (h : g.transCompose) (children head) :
    b.Produces w.runtime δ children head ↔
      named b δ (if children.isEmpty then "trans" else "compose") children head := by
  constructor
  · rintro ⟨k, ρ, guard, calls, eq⟩
    refine ⟨k, ρ, ?_, guard, calls, eq⟩
    have count : children.length = callCount (List.ofFn (memberNames g.members)) (g.rules.get k).premise.val := by
      rw [← calls, List.length_map]
      exact (b.links k).callCount
    obtain ⟨label, n⟩ | ⟨label, n⟩ := h.2 k
    · have empty : children = [] := List.eq_nil_of_length_eq_zero (count.trans n)
      rw [label, empty]; rfl
    · have ne : children ≠ [] := fun eq => by rw [eq, n] at count; cases count
      rw [label]; simp [ne]
  · rintro ⟨k, ρ, _, rest⟩
    exact ⟨k, ρ, rest⟩

def expands (x : Fact w.types b.sig δ) : Prop :=
  ∃ seed, named b δ "trans" [] seed ∧
    Relation.ReflTransGen (fun y z => named b δ "compose" [y] z) seed x

theorem compose_iff {Y : @Model w.types (Source.Adapter.fragment b)}
    (hi : Source.Adapter.Interprets b Y) (h : g.transCompose) (i : Fin g.members.length)
    (xs : Args w.types b.sig δ i) :
    letI := w.types
    Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ expands b δ ⟨i, xs⟩ := by
  have lin : Linear g.members g.rules := by
    intro k
    obtain ⟨_, e⟩ | ⟨_, e⟩ := h.2 k <;> omega
  rw [hi.linear_iff lin δ i xs]
  unfold Linked.Reachable expands
  simp_rw [produces b δ h]
  rfl

end

/-- In a checked file, finite derivations from typed source operands
are exactly the nonempty paths of named instances. -/
theorem source_paths {r v path} {g : Group} (a : Source.Syntax.Group r v path g.members g.rules)
    (profile : g.transCompose) (δ : TyEnv a.linked.ps.length) (i : Fin g.members.length)
    (xs : Args a.world.types a.linked.sig δ i) :
    Silmaril.Semantics.SOS.Derives (a.instances δ) ⟨i, xs⟩ ↔ expands a.linked δ ⟨i, xs⟩ :=
  (a.accepts_iff δ i xs).symm.trans (compose_iff a.linked δ a.model profile i xs)

/-- Canonical installed predicates for the two kinds of composition. -/
def Paths (v : World) (path : Key) (g : Group) : Prop :=
  ∃ (w : World) (s : Scope) (b : Linked (Source.Adapter.environment s) w s g.members g.rules)
    (e : v.types = w.types) (f : Hom (w.frag.sum (Source.Adapter.fragment b)) v.frag),
    s.path = path ∧
    letI := w.types
    let Y := (v.frame.runtimeAt e).reduct (Hom.right.comp f)
    (v.frame.runtimeAt e).reduct (Hom.left.comp f) = w.runtime ∧
    (∀ i, v.lookup (s.key (memberNames g.members i)) =
      some (Entry.map (Hom.right.comp f) ⟨_, .rel i⟩)) ∧
    ∀ δ (i : Fin g.members.length) (xs : Args w.types b.sig δ i),
      Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ expands b δ ⟨i, xs⟩

theorem paths {v path} {g : Group} (real : Source.Adapter.Realized v path g.members g.rules)
    (profile : g.transCompose) : Paths v path g := by
  obtain ⟨w, s, b, hp, _, e, f, hold, hi, hk⟩ := real
  exact ⟨w, s, b, e, f, hp, hold, fun i => hk ⟨_, .rel i⟩, fun δ => compose_iff b δ hi profile⟩

def both? : Surface.ExprNode → Option (Surface.Expr × Surface.Expr)
  | .paren ⟨_, e⟩ => both? e
  | .binop l op r => if op.val == "&&" then some (l, r) else none
  | _ => none

/-- Inspect a call with path arguments, retaining components and order. -/
def pathsOf (args : List Surface.Expr) : Option (List Key) :=
  args.mapM fun e => match e.val with
    | .ident p => some (components p)
    | _ => none

def call? (e : Surface.Expr) : Option (String × List Key) := do
  let ⟨(name, args), _⟩ ← spine 256 e
  return (name, ← pathsOf args)

end PPCRules
