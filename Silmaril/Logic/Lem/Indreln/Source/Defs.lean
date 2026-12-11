module

public import Silmaril.Logic.Lem.Elaboration.Layout.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Rule.Defs
public import Silmaril.Logic.Lem.Indreln.Source.Requests.Defs
public import Silmaril.Logic.Lem.Indreln.Generation.Predicate.Defs

/-! # Interface for linking one active inductive declaration -/

@[expose] public section

namespace Silmaril.Logic.Lem.Indreln.Source

open Core
open Elaboration (Scope World Key Entry)

/-- The linker derives earlier relation identities and occupied type
spellings from its lexical scope. Standalone callers can supply both. -/
structure Environment where
  types : Types := .initial
  relations : List Key := []
  typeNames : List String := []
  witnessed : List Key := []

def reserved : List String := ["bool", "nat", "unit", "input", "output", "list", "option", "unique", "pure"]

variable (E : Environment) (w : World) (s : Scope) (rs : List Surface.Relation)

def Header (ps : List String) (r : Surface.Relation) (t : Telescope ps.length) : Prop :=
  Elaboration.parameters r.scheme.quant = some ps ∧
    E.types.forms ps r.scheme.body.val (Binders.predTy t.types)

def context (ps : List String) (σ : Signature ps.length rs.length) : Context w ps σ :=
  { visible := s.visible, blocked := if generates rs then E.relations else [], names := memberNames rs
    guardBlocked := if (witnessNames rs).isEmpty then [] else E.witnessed
    noModes := rs.all (fun r => r.functions.isEmpty) }

variable {n : Nat} {σ : Signature n rs.length}

def FitsSpec (x : String) (expected : Scheme) : Prop :=
  x ∉ s.defined ∧ x ∉ s.aliases ∧ x ∉ s.inactiveNames ∧
    ((s.pending.lookup x).map Elaboration.Signature.scheme).getD expected = expected

instance (x : String) (expected : Scheme) : Decidable (FitsSpec s x expected) := by
  unfold FitsSpec
  infer_instance

def Fresh (B : Block w.frag σ) : Prop :=
  let values := List.ofFn B.names ++ extras rs B
  values.Nodup ∧ "&&" ∉ values ∧ (∀ x ∈ values, (w.lookup (s.key x)).isNone) ∧
    (∀ i, FitsSpec s (B.names i) ⟨n, predicateTypes σ i⟩) ∧
    (∀ x ∈ extras rs B, s.available x) ∧ (witnessNames rs).Nodup ∧
    (∀ x ∈ witnessNames rs, x ∉ reserved ++ E.typeNames) ∧
    (generates rs = true → n = 0)

instance (B : Block w.frag σ) : Decidable (Fresh E w s rs B) := by
  unfold Fresh
  infer_instance

/-- Indexed evidence keeps every header, rule, binder and request in
source order. No relation name is installed while checking expressions. -/
structure Linked (rules : List Surface.Rule) where
  ps : List String
  rigid : ps.Nodup
  sig : Signature ps.length rs.length
  headers : ∀ i, Header E ps (rs.get i) (sig i)
  clauses : (k : Fin rules.length) → Rule w.frag sig
  links : ∀ k, RuleLinks (context E w s rs ps sig) E.types (rules.get k) (clauses k)
  wf : WellFormed (memberNames rs) (List.ofFn clauses)
  fresh : Fresh E w s rs ⟨memberNames rs, List.ofFn clauses, wf⟩
  deps : Dependencies rs ⟨memberNames rs, List.ofFn clauses, wf⟩
  request : ∀ i j, Request rs sig i j

structure Export (target : Surface.Target) (d : Surface.Decl) where
  targets : Surface.Targets
  members : List Surface.Relation
  rules : List Surface.Rule
  original : d.val = .relations targets members rules
  active : Elaboration.selected target targets = true
  linked : Linked E w s members rules

namespace Linked

variable {E w s rs} {rules : List Surface.Rule} (b : Linked E w s rs rules)

def block : Block w.frag b.sig := ⟨memberNames rs, List.ofFn b.clauses, b.wf⟩

def key (i : Fin rs.length) := s.key (b.block.names i)

def nextEnv : Environment :=
  {E with relations := List.ofFn b.key ++ E.relations, typeNames := witnessNames rs ++ E.typeNames,
          witnessed := (rs.filterMap fun r => r.witness.map fun _ => s.key r.name.val) ++ E.witnessed}

/-- Generated values have a separate typed interface. Bind their names
too, so a missing Core lowering cannot expose a shadowed import. -/
def nextScope : Scope :=
  (List.ofFn b.block.names ++ extras rs b.block).foldl Scope.bind s

def relationAt (k : Key) : Option (Entry (declarations b.sig)) :=
  ((List.finRange rs.length).find? fun i => b.key i == k).map fun i => ⟨_, Symbol.rel i⟩

/-- The shared batch operation transports earlier definitions, inline
expansions and typed notes to the extended signature. -/
def worldWith (impl : [TypeModel] → Model (declarations b.sig))
    (runtime : @Model w.types (declarations b.sig) := @impl w.types) : World :=
  w.batch b.relationAt runtime impl

/-- The names in a batch are independent of its model. Use the same
projection as `world` so that lookup lemmas apply there definitionally. -/
def lookup : Key → Option (Entry (w.frag.sum (declarations b.sig))) :=
  (b.worldWith (fun [_] ty _ δ => (ty.body.denote δ).point)).lookup

/-- This executable path needs no implementation hypothesis. Ground
search, with a checked order or a proved measure, realizes the predicates. -/
def executableWorld (plan : (T : TypeModel) → (m : @Model T w.frag) →
    Generation.GroundPlan m b.block) : World :=
  b.worldWith (fun [t : TypeModel] => (plan t w.model).model) (plan w.types w.runtime).model

/-- The full-predicate interpretation. -/
noncomputable def world : World :=
  b.worldWith (fun [_] => (Compile.definitions b.block).model (Compile.model w.model))
    (@Definitions.model w.types _ _ (Compile.definitions b.block) (Compile.model w.runtime))

/-- A name lookup returns a source index, never an independently
constructed mode. All names are local to the declaration's scope. -/
def function? (_b : Linked E w s rs rules) (x : String) :
    Option {p : Σ i, Functions rs i // functionName rs p.1 p.2 = x} :=
  (List.finRange rs.length).findSome? fun i =>
    (List.finRange (rs.get i).functions.length).findSome? fun j =>
      if h : functionName rs i j = x then some ⟨⟨i, j⟩, h⟩ else none

def checker? (_b : Linked E w s rs rules) (x : String) :
    Option {i : Fin rs.length // (rs.get i).check.map (·.val) = some x} :=
  (List.finRange rs.length).findSome? fun i =>
    if h : (rs.get i).check.map (·.val) = some x then some ⟨i, h⟩ else none

def constructor? (x : String) :
    Option {k : Generation.Slot b.block //
      (rs.get (Generation.clause b.block k).head.rel).witness.isSome ∧
        Generation.constructorName (Generation.clause b.block k) = x} :=
  (List.finRange b.block.rules.length).findSome? fun k =>
    let r := Generation.clause b.block k
    if h : (rs.get r.head.rel).witness.isSome ∧ Generation.constructorName r = x then
      some ⟨k, h⟩ else none

def mode (i : Fin rs.length) (j : Functions rs i) := (b.request i j).val

variable {T : TypeModel} {δ : TyEnv b.ps.length}

def execute (M : Model w.frag) (eqs : Generation.EqualArgs T b.sig δ)
    (i : Fin rs.length) (j : Functions rs i) :=
  (b.mode i j).execute M eqs b.block

def check (M : Model w.frag) (eqs : Generation.EqualArgs T b.sig δ)
    (i : Fin rs.length) (v : Generation.Witness T δ b.block i) :=
  Generation.check M eqs v

end Linked
end Silmaril.Logic.Lem.Indreln.Source
