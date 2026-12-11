module

public import Silmaril.Logic.Lem.Elaboration.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Generated.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Result.Keys.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Adapter.Witness.Prepare
public import Silmaril.Logic.Lem.Indreln.Source.Check
public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Thms
public import Silmaril.Logic.Lem.Indreln.Generation.Finite.Thms
public import Silmaril.Logic.Lem.Indreln.Source.Thms
import Silmaril.Proofs.Logic.Lem.Indreln.Source.Adapter

/-! # Atomic installation of all requested predicate and generated symbols -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source.Adapter

open Core
open Elaboration (Scope World Key Entry Frame Publication Rules Primitives)

variable {w : World} {s : Scope} {rs : List Surface.Relation} {rules : List Surface.Rule}
  (b : Linked (environment s) w s rs rules)

/-- Additional groupings come from original checker or function
requests on a typed relation header. -/
theorem publication_schemeKey {item} (h : item ∈ (publication s rs rules).schemeKeys) :
    (∃ r ∈ rs, ∃ k : CheckerKey s r, k.binding = item) ∨
    (∃ r ∈ rs, ∃ j, ∃ k : FunctionKey s r j, k.binding = item) :=
  Proofs.publication_schemeKey h

/-- Specialization to groups that request no functions. -/
theorem publication_checkerKey {item} (h : item ∈ (publication s rs rules).schemeKeys)
    (no : ∀ r ∈ rs, r.functions = []) :
    ∃ r ∈ rs, ∃ k : CheckerKey s r, k.binding = item := by
  rcases publication_schemeKey h with hc | ⟨r, hr, j, _⟩
  · exact hc
  · exact (j.cast (congrArg List.length (no r hr))).elim0

/-- At an installed name both scopes retain the original promise, if
present, and otherwise select exactly the published grouping. -/
theorem installed_slot {x : String} (d : Surface.DeclNode)
    (hx : x ∈ (publication s rs rules).values) :
    let p := publication s rs rules
    let out := s.install p d
    out.visible.schemeSlot (s.key x) = some (s.promisedKey x <|> p.schemeKeys.lookup x) ∧
      out.exports.schemeSlot (s.key x) = some (s.promisedKey x <|> p.schemeKeys.lookup x) :=
  Proofs.installed_slot d hx

theorem fresh (ha : Advertised b) (k c) (h : lookup b k = some c) : w.lookup k = none :=
  Proofs.fresh b ha k c h

theorem unique (k l c) (h : lookup b k = some c) (g : lookup b l = some c) : k = l :=
  (Proofs.symbol_key b h).symm.trans (Proofs.symbol_key b g)

theorem lookup_exact (ha : Advertised b) (c : Entry (fragment b)) :
    lookup b (s.key (spelling b c)) = some c :=
  Proofs.lookup_exact b ha c

/-- Fresh, independently advertised names also identify each symbol of
this batch. Later comparisons need no equality on the earlier fragment. -/
theorem spelling_injective (ha : Advertised b) : Function.Injective (spelling b) := by
  intro x y e
  have h := lookup_exact b ha x
  rw [e, lookup_exact b ha y] at h; exact Option.some.inj h.symm

def symbolEq (ha : Advertised b) : (fragment b).SymbolEq :=
  .ofDecidable fun ty x y =>
    if h : spelling b ⟨ty, x⟩ = spelling b ⟨ty, y⟩ then
      isTrue (eq_of_heq (Sigma.mk.inj (spelling_injective b ha h)).2)
    else isFalse fun e => h (by rw [e])

theorem symbolEq_iff (ha : Advertised b) (ty : Scheme) (x y : (fragment b).Const ty) :
    (symbolEq b ha ty x y).isSome ↔ x = y :=
  Fragment.SymbolEq.ofDecidable_iff _ ty x y

/-- The previous frame fixes the interpretation of guards and operands,
including the data and list primitives used before installation. -/
theorem represents_of_justified {t span ts pub v u}
    (h : Justified t w.frame s ⟨span, .relations ts rs rules⟩ pub v.frame)
    (ext : Elaboration.Extension v u) :
    ∃ (prev : World) (l : Linked (environment s) prev s rs rules),
      w.frame = prev.frame ∧ Advertised l ∧ Represents l u.frame :=
  Proofs.represents_of_justified h ext

theorem policy_owns (t : Surface.Target) : OwnsRelations (policy t) :=
  fun _ _ _ _ _ _ _ _ h => h.resolve_right fun ⟨_, bad⟩ => bad

theorem OwnsRelations.union {l r : Rules} (hl : OwnsRelations l) (hr : OwnsRelations r)
    (eq : l.target = r.target) : OwnsRelations (l.union r eq) :=
  Proofs.owns_union hl hr eq

theorem realized_of_justified {t span ts pub v u}
    (h : Justified t w.frame s ⟨span, .relations ts rs rules⟩ pub v.frame)
    (ext : Elaboration.Extension v u) : Realized u s.path rs rules :=
  Proofs.realized_of_justified h ext

/-- Every active source occurrence reaches the final designated model
with the full set of typed symbols and their rule semantics. -/
theorem source_relations {r : Rules} (own : OwnsRelations r) {D inputs path ts}
    (a : Elaboration.DevelopmentWith r D inputs)
    (src : Elaboration.InSources inputs path (.relations ts rs rules)) (on : Elaboration.selected r.target ts) :
    Realized a.world path rs rules :=
  Proofs.source_relations own a src on

variable {b} in
/-- The same canonical embedding transports every sentence, including
higher-order uses of generated ordered lists, choices and checkers. -/
theorem Represents.sentences {v : Frame} (h : Represents b v) :
    ∃ (f : Hom (w.frag.sum (fragment b)) v.frag) (Y : @Model w.types (fragment b)),
      Interprets b Y ∧ (∀ c, v.lookup (s.key (spelling b c)) = some (c.map (Hom.right.comp f))) ∧
      ∀ p : Sentence (w.frag.sum (fragment b)),
        (p.map f).holds ⟨v.types, v.runtime⟩ ↔ p.holds ⟨w.types, @Model.sum w.types _ _ w.runtime Y⟩ :=
  Proofs.sentences b h

variable {b} in
/-- Read the installed predicate directly from the source-indexed clauses. -/
theorem Interprets.guards_iff {Y : @Model w.types (fragment b)} (h : Interprets b Y)
    (only : GuardsOnly rs rules) (δ : TyEnv b.ps.length) (i : Fin rs.length) (xs : Args w.types b.sig δ i) :
    letI := w.types
    Binders.applyPred (b.sig i).types (Y _ (.rel i) δ) xs = true ↔ ∃ k ρ,
      Generation.guards w.runtime δ ρ (b.clauses k).premise = true ∧
        (b.clauses k).head.fact w.runtime δ ρ = ⟨i, xs⟩ := by
  let _ := w.types
  rw [h.1 i δ, ← Compile.value_eq, Compile.eval_declaration]
  exact b.guards_iff w.runtime δ only i xs

variable {b} in
/-- The expanded internal HOL declaration denotes the installed predicate. -/
theorem Interprets.hol_iff {Y : @Model w.types (fragment b)} (h : Interprets b Y)
    (i : Fin rs.length) (δ : TyEnv b.ps.length) :
    letI := w.types
    ∀ (Q : Model ⟨Compile.Quantifier⟩) ν y,
      @HOL.Eval _ _ (Core.ToHOL.families _ δ) (Core.ToHOL.primitives (Indreln.ToHOL.model w.runtime Q) δ)
        _ _ ν (Core.ToHOL.env (Γ := Fin.elim0) _ δ (fun j => j.elim0))
        (Indreln.ToHOL.declaration b.block i).tm (Core.ToHOL.ty _ (predicateTypes b.sig i)) y ↔
        y = Core.ToHOL.encode _ δ (predicateTypes b.sig i) (Y _ (.rel i) δ) := by
  intro Q ν y
  rw [h.1 i δ]
  exact Indreln.ToHOL.eval_declaration_iff w.runtime Q δ ν b.block i y

section
abbrev Full (D : TypeModel) := {Q : @Model D ⟨Compile.Quantifier⟩ // Q = @Compile.quantifierModel D}

variable {D : TypeModel} (Q : Full D)

/-- Quantification over a type parameter is independent of nominal carriers. -/
def Full.specialize (T : TypeModel) : @Model T ⟨Compile.Quantifier⟩
  | _, .all, δ => Q.val _ .all δ

theorem Full.specialize_eq (T : TypeModel) : Q.specialize T = @Compile.quantifierModel T := by
  funext _ c δ; cases c
  unfold specialize; rw [Q.property]; rfl

end

abbrev NoModes (rs : List Surface.Relation) :=
  ∀ i : Fin rs.length, (rs.get i).functions.length = 0

/-- Predicate interpretations from certified search, a finite table,
or full quantification when no search function is requested. -/
inductive Strategy where
  | ranked (plan : (T : TypeModel) → (M : @Model T w.frag) → Generation.GroundPlan M b.block)
  | scheduled (level : Fin rs.length → Nat) (ok : Generation.Schedule.Grounded b.block level)
  | finite (assign : ∀ T δ, Generation.Finite.Assignments T δ b.block)
  | quantified (Q : Full w.types) (no : NoModes rs)

structure Program where
  strategy : Strategy b
  eqs : ∀ T δ, Generation.EqualArgs T b.sig δ
  carriers : generates rs = true → Carriers b w.types
  level : Fin rs.length → Nat
  ready : ModesReady b
  total : ∀ δ, Totality.Checked b w.runtime level δ (eqs w.types δ)

namespace Program

variable {b} (p : Program b)

def predicates (T : TypeModel) (M : @Model T w.frag) : @Model T (declarations b.sig) :=
  match p.strategy with
  | .ranked plan => (plan T M).model
  | .scheduled level ok => Generation.Schedule.model M b.block (p.eqs T) level ok
  | .finite assign => Generation.Finite.model M (assign T) (p.eqs T)
  | .quantified Q _ => (Compile.definitions b.block).model (M.sum (Data.model.sum (Q.specialize T)))

theorem predicates_eq (T : TypeModel) (M : @Model T w.frag) :
    p.predicates T M = (Compile.definitions b.block).model (Compile.model M) := by
  unfold predicates; cases p.strategy with
  | ranked plan => exact (plan T M).model_eq
  | scheduled level ok => exact Generation.Schedule.model_eq M b.block b.all_conjunctive (p.eqs T) level ok
  | finite assign => exact Generation.Finite.model_eq M b.all_conjunctive (assign T) (p.eqs T)
  | quantified Q _ => simp only [Full.specialize_eq, Compile.model]

def runtime : @Model w.types (fragment b)
  | _, .rel i, δ => p.predicates w.types w.runtime _ (.rel i) δ
  | _, .extra h x, δ =>
    evaluate b (p.carriers h) w.runtime δ (p.eqs w.types δ) p.level p.ready (p.total δ) x

theorem predicate_value (i : Fin rs.length) (δ : TyEnv b.ps.length) :
    p.runtime _ (.rel i) δ = characteristic (b.block.denotes w.runtime δ) i := by
  rw [runtime, p.predicates_eq]
  exact Compile.value_eq w.runtime δ b.block i

theorem generated_value (h : generates rs = true) (x : Item b) (δ : TyEnv b.ps.length) :
    Meaning b (p.carriers h) w.runtime δ x (p.runtime _ (.extra h x) δ) :=
  evaluate_correct b _ _ _ _ p.level p.ready (p.total δ) x

theorem interprets : Interprets b p.runtime :=
  ⟨p.predicate_value, fun h => ⟨_, p.generated_value h⟩⟩

/-- Outside the designated carriers, nominal witness and optional types
need not be realized. Only predicate meanings are transported there. -/
def abstractModel (T : TypeModel) : @Model T (fragment b)
  | _, .rel i, δ => p.predicates T w.model _ (.rel i) δ
  | _, .extra _ x, δ => (x.type.denote δ).point

/-- The primitive table stores the designated representative. Its
semantic obligations are discharged by `interprets` in the policy. -/
def package (ha : Advertised b) : Primitives w where
  frag := fragment b
  symbolEq := symbolEq b ha
  names := lookup b
  fresh := fresh b ha
  unique := unique b
  reference := p.runtime
  implementation := p.runtime
  correct := rfl
  abstractModel := fun [T : TypeModel] => p.abstractModel T

theorem installed (ha : Advertised b) : (w.install (p.package ha)).frame = frame b p.runtime :=
  rfl

theorem installed_lookup (ha : Advertised b) (c : Entry (fragment b)) :
    (w.install (p.package ha)).lookup (s.key (spelling b c)) = some (c.map Hom.right) := by
  simp only [World.install, World.batch, package, lookup_exact b ha c]

/-- Later declarations, including those in importing files, preserve
all three generated meanings and predicate leastness. -/
theorem preserved (ha : Advertised b) {v : World} (ext : Elaboration.Extension (w.install (p.package ha)) v) :
    Interprets b (@Model.reduct w.types _ _ (Hom.right.comp ext.hom) (v.runtimeAt ext.types_eq)) := by
  exact (congrArg (Interprets b) ((p.package ha).agreement ext)).mpr p.interprets

/-- A later world uses the very same result and witness encodings at
every type assignment. Each name comes from the linked request or rule. -/
theorem generated_at (ha : Advertised b) {v : World} (ext : Elaboration.Extension (w.install (p.package ha)) v)
    (hg : generates rs) (x : Item b) :
    let ty : Scheme := ⟨b.ps.length, x.type⟩
    let c := (Hom.right.comp ext.hom) ty (.extra hg x)
    v.lookup (s.key x.name) = some ⟨ty, c⟩ ∧
      ∀ δ, Meaning b (p.carriers hg) w.runtime δ x (v.runtimeAt ext.types_eq ty c δ) := by
  refine ⟨ext.lookup (p.installed_lookup ha ⟨_, .extra hg x⟩), ?_⟩
  exact fun δ => (congrArg (fun Y : @Model w.types (fragment b) =>
    Meaning b (p.carriers hg) w.runtime δ x (Y _ (.extra hg x) δ)) ((p.package ha).agreement ext)).mpr
    (p.generated_value hg x δ)

end Program

variable {r : Rules} {t : Surface.Target} {d : Surface.Decl} {pub : Publication}

def installation (hp : (policy t).Included r) (hr : w.rules = some r)
    (a : Export (environment s) w s t d) (ha : Advertised a.linked)
    (he : pub = publication s a.members a.rules) (p : Program a.linked) :
    Elaboration.Installation w s d pub where
  world := w.install (p.package ha)
  extension := .install _ _ (by simp [hr])
  justified := ⟨r, hr, hp.2.2.1 _ _ _ _ _
    ⟨w, a, p.runtime, rfl, he, ha, p.interprets, p.installed ha⟩⟩

/-- A realization is asked for only when the declaration requests
generated symbols. Clients may provide more general witness carriers. -/
abbrev Realizer (D : TypeModel) := ∀ {w s rs rules} (b : Linked (environment s) w s rs rules),
  Option (Carriers b D)

def Layouts.realizeIn (ls : Layouts) (base : TypeModel) {D : TypeModel}
    (agree : Datatype.Agrees ls.heads D (ls.extend base)) (results : Results D) : Realizer D :=
  fun b => ls.carriers base agree results b

def Layouts.realize (ls : Layouts) (base : TypeModel := .unit) : Realizer (ls.types base) :=
  ls.realizeIn base (types_agree ls base) (ls.results base)

def chooseStrategy (eqs : ∀ T δ, Generation.EqualArgs T b.sig δ)
    (level : Fin rs.length → Nat) : Option (Strategy b) :=
  if ho : Generation.Ordered b.block level then
    some (.ranked fun T M => Generation.GroundPlan.ordered (M := M) (eqs T) level ho)
  else if hs : Generation.Schedule.Grounded b.block level then some (.scheduled level hs)
  else if hf : Generation.Finite.Small b.block then
    some (.finite fun _ δ => Generation.Finite.assignments hf δ)
  else none

def compile (realize : Realizer w.types) (span : Surface.Span) (level : Fin rs.length → Nat) :
    Elaboration.Check (Program b) := do
  let some eqs := Generation.argumentEq b.sig
    | Elaboration.reject span "cannot decide predicate argument equality"
  let some strategy := chooseStrategy b eqs level
    | Elaboration.reject span "need decreasing scheduled calls or at most eight Boolean locals per rule"
  if ready : ModesReady b then
    let some checked := Totality.verify b w.runtime level (eqs w.types)
      | Elaboration.reject span "cannot prove mode termination or pure singleton success on all inputs"
    if hg : generates rs = true then
      let some c := realize b | Elaboration.reject span "unrealized generated value carriers"
      return ⟨strategy, eqs, fun _ => c, level, ready, checked.down⟩
    else return ⟨strategy, eqs, fun h => (hg h).elim, level, ready, checked.down⟩
  else Elaboration.reject span "unsupported or undetermined generated function mode"

/-- Propose heights by bounded relaxation. The ensuing order check
validates every dependency independently of this heuristic. -/
def heights : Nat → Vector Nat rs.length
  | 0 => Vector.replicate _ 0
  | k+1 =>
    let prev := heights k
    Vector.ofFn fun i =>
      b.block.rules.foldl (fun h r =>
        if r.head.rel = i then
          (Generation.calls r.premise).foldl (fun n a => max n (prev.get a.rel + 1)) h
        else h) 0

/-- Complete source and publication evidence before choosing a model. -/
structure Batch (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (pub : Publication) where
  group : Export (environment s) w s t d
  published : pub = publication s group.members group.rules
  advertised : Advertised group.linked
  compatible : w.compatibleNames (lookup group.linked)

def checkBatchCore (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (pub : Publication)
    (go? : Option (Reader w s.visible)) (generatedSchemes := false) :
    Elaboration.Check (Batch t w s d pub) := do
  let a ← linkDecl (environment s) w s t d (go? := go?)
  if !generatedSchemes && generates a.members && !a.linked.ps.isEmpty then
    Elaboration.reject d.span "polymorphic generation requires a scheme implementation"
  if he : pub = publication s a.members a.rules then
    if ha : Advertised a.linked then
      if hc : w.compatibleNames (lookup a.linked) then return ⟨a, he, ha, hc⟩
      else Elaboration.reject d.span "inductive symbols conflict with numeric families"
    else Elaboration.reject d.span "missing or conflicting generated symbols"
  else Elaboration.reject d.span "incorrect inductive publication"

/-- A successful direct check is independent of the surrounding adapters.
Groups requesting search also keep their original checks and diagnostics. -/
def checkBatch (t : Surface.Target) (w : World) (s : Scope) (d : Surface.Decl) (pub : Publication)
    (go? : Option (Reader w s.visible) := none) (generatedSchemes := false) :
    Elaboration.Check (Batch t w s d pub) :=
  let direct := checkBatchCore t w s d pub none generatedSchemes
  match go? with
  | none => direct
  | some go =>
    match direct with
    | .ok g => .ok g
    | .error e =>
      match d.val with
      | .relations _ rs _ =>
        if NoModes rs then checkBatchCore t w s d pub (some go) generatedSchemes else .error e
      | _ => .error e

theorem checkBatch_preserved {g : Batch t w s d pub} (checked : checkBatch t w s d pub = .ok g)
    (go : Reader w s.visible) : checkBatch t w s d pub (some go) = .ok g := by
  change checkBatchCore t w s d pub none = .ok g at checked
  simp only [checkBatch, checked]

theorem checkBatch_modes {ts} (hd : d.val = .relations ts rs rules) (hg : ¬ NoModes rs)
    (go : Reader w s.visible) : checkBatch t w s d pub (some go) = checkBatch t w s d pub := by
  simp only [checkBatch, hd, hg, ↓reduceIte]
  cases checkBatchCore t w s d pub none <;> rfl

def Batch.executable (g : Batch t w s d pub) (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) : Elaboration.Check (Elaboration.Installation w s d pub) := do
  let b := g.group.linked
  let p ← compile b realize d.span (heights b g.group.members.length).get
  return installation hp hr g.group g.advertised g.published p

def install (hp : (policy t).Included r) (hr : w.rules = some r)
    (realize : Realizer w.types) (s : Scope) (d : Surface.Decl) (pub : Publication)
    (go? : Option (Reader w s.visible) := none) :
    Elaboration.Check (Elaboration.Installation w s d pub) := do
  let ⟨g⟩ ← (checkBatch t w s d pub go?).map ULift.up
  g.executable hp hr realize

def hooksIn (hp : (policy t).Included r) (D : TypeModel)
    (realize : Realizer D := fun _ => none) : Elaboration.Hooks (some r) D where
  plan := plan
  install w hr hd s d pub go :=
    if d.val matches .relations .. then some (install (w := w) hp hr (hd.symm ▸ realize) s d pub (some go)) else none

def adapter (t : Surface.Target) (D : TypeModel) (realize : Realizer D := fun _ => none) :
    Elaboration.Adapter (policy t) D :=
  fun _ i => hooksIn i.rules D realize

def hooks (t : Surface.Target) (D : TypeModel) (realize : Realizer D := fun _ => none) :=
  (adapter t D realize).hooks

end Silmaril.Logic.Lem.Indreln.Source.Adapter
