module

public import Silmaril.Semantics.StateOps.Defs
public import Silmaril.Semantics.TranslationCeiling.Defs

/-! An evidence order inside one binding. The finite support interface also
accepts derivations from other syntax and execution relations. -/

@[expose] public section
namespace Silmaril.Semantics.PureCallEvidence

/-- Each support lists the positive facts needed by one derivation of an observation. -/
structure FiniteDerivations (Fact Input Obs : Type*) where
  supports : Input → Obs → List Fact → Prop

def FiniteDerivations.accepts {Fact Input Obs : Type*}
    (d : FiniteDerivations Fact Input Obs) (facts : Set Fact) : SetRel Input Obs :=
  {p | ∃ used, d.supports p.1 p.2 used ∧ ∀ f ∈ used, f ∈ facts}

/-- The inventory fixes types and operation metadata at each covered symbol.
The two open roles have distinct symbol names and nonempty effect rows. -/
structure Binding (ABI Effect : Type) where
  operation : String → StateOps.Operation ABI Effect
  name_eq : ∀ s, (operation s).name = s
  input : String → Type
  output : String → Type
  covered : Set String
  malloc : String
  free : String
  distinct : malloc ≠ free
  malloc_effects : (operation malloc).effects ≠ []
  free_effects : (operation free).effects ≠ []
  pure_effects : ∀ s ∈ covered, (operation s).effects = []

variable {ABI Effect : Type}

abbrev Binding.Pure (b : Binding ABI Effect) := {s // s ∈ b.covered}

structure Binding.Fact (b : Binding ABI Effect) where
  symbol : b.Pure
  arg : b.input symbol.val
  result : b.output symbol.val

/-- Pointwise denotations of pure definitions over the covered signatures. -/
abbrev Binding.Interpretation (b : Binding ABI Effect) :=
  (s : b.Pure) → b.input s.val → b.output s.val

/-- Definitions contribute all their input-output pairs at the known symbols. -/
def Binding.graph (b : Binding ABI Effect) (defs : b.Interpretation)
    (known : Set b.Pure) : Set b.Fact :=
  {f | f.symbol ∈ known ∧ defs f.symbol f.arg = f.result}

def Binding.Agrees (b : Binding ABI Effect) (facts : Set b.Fact)
    (interpret : b.Interpretation) : Prop :=
  ∀ f ∈ facts, interpret f.symbol f.arg = f.result

/-- A change of names and typed values. Operation metadata must agree on every
active symbol. The symbol equivalence preserves distinctness at the name level. -/
structure Reindexing (b c : Binding ABI Effect) where
  symbol : String ≃ String
  covered : ∀ s, s ∈ b.covered ↔ symbol s ∈ c.covered
  malloc : symbol b.malloc = c.malloc
  free : symbol b.free = c.free
  input : ∀ s, b.input s ≃ c.input (symbol s)
  output : ∀ s, b.output s ≃ c.output (symbol s)
  operation : ∀ s, s ∈ b.covered ∨ s = b.malloc ∨ s = b.free →
    { b.operation s with name := symbol s } = c.operation (symbol s)

def Reindexing.fact {b c : Binding ABI Effect} (r : Reindexing b c) (f : b.Fact) : c.Fact :=
  ⟨⟨r.symbol f.symbol.val, (r.covered _).mp f.symbol.property⟩,
    r.input _ f.arg, r.output _ f.result⟩

/-- Finite acyclic call syntax. Each continuation receives the typed reply to
its call. Only covered pure symbols can occur in the pure-call constructor. -/
inductive Program (b : Binding ABI Effect) (Result : Type) where
  | ret (result : Result)
  | pureCall (s : b.Pure) (arg : b.input s.val) (next : b.output s.val → Program b Result)
  | malloc (arg : b.input b.malloc) (next : b.output b.malloc → Program b Result)
  | free (arg : b.input b.free) (next : b.output b.free → Program b Result)

/-- Open reply relations supplied by the surrounding model. The model fixes
these for all evidence sets in one executor family. -/
structure OpenReplies (b : Binding ABI Effect) where
  malloc : SetRel (b.input b.malloc) (b.output b.malloc)
  free : SetRel (b.input b.free) (b.output b.free)

variable {b : Binding ABI Effect} {Result : Type}

/-- A single call path. The list retains its pure-call premises in call order. -/
inductive Supports (openReplies : OpenReplies b) : Program b Result → Result → List b.Fact → Prop
  | ret (result : Result) : Supports openReplies (.ret result) result []
  | pureCall {s : b.Pure} {arg : b.input s.val} {reply : b.output s.val}
      {next : b.output s.val → Program b Result} {result : Result} {used : List b.Fact} :
      Supports openReplies (next reply) result used →
      Supports openReplies (.pureCall s arg next) result (⟨s, arg, reply⟩ :: used)
  | malloc {arg : b.input b.malloc} {reply : b.output b.malloc}
      {next : b.output b.malloc → Program b Result} {result : Result} {used : List b.Fact} :
      (arg, reply) ∈ openReplies.malloc →
      Supports openReplies (next reply) result used →
      Supports openReplies (.malloc arg next) result used
  | free {arg : b.input b.free} {reply : b.output b.free}
      {next : b.output b.free → Program b Result} {result : Result} {used : List b.Fact} :
      (arg, reply) ∈ openReplies.free →
      Supports openReplies (next reply) result used →
      Supports openReplies (.free arg next) result used

def callPaths (openReplies : OpenReplies b) : FiniteDerivations b.Fact (Program b Result) Result :=
  ⟨Supports openReplies⟩

def execute (openReplies : OpenReplies b) (facts : Set b.Fact) :
    SetRel (Program b Result) Result :=
  (callPaths openReplies).accepts facts

/-- The reference interpreter computes pure replies from a fixed interpretation
and uses the supplied open reply relations at the two effectful roles. -/
def Program.interpret (openReplies : OpenReplies b) (pure : b.Interpretation) :
    Program b Result → Result → Prop
  | .ret value, result => value = result
  | .pureCall s arg next, result => (next (pure s arg)).interpret openReplies pure result
  | .malloc arg next, result =>
    ∃ reply, (arg, reply) ∈ openReplies.malloc ∧ (next reply).interpret openReplies pure result
  | .free arg next, result =>
    ∃ reply, (arg, reply) ∈ openReplies.free ∧ (next reply).interpret openReplies pure result

def concrete (openReplies : OpenReplies b) (pure : b.Interpretation) :
    SetRel (Program b Result) Result :=
  {p | p.1.interpret openReplies pure p.2}

end Silmaril.Semantics.PureCallEvidence
