module
public import Silmaril.Formats.Lemon.Semantics.Execution.SourceLoop.Acceptance.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Emitted.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Construction.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.First.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Extended

@[expose] public section
namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted

open Silmaril.Formats.Lemon
open Semantics
open Table.Construction (Witness)
open Table.Construction.Propagation (Address)
open Table.Construction.Actions (ActionWitness)
open Table.Runtime.Normalization

def Profile.configuration : Profile → Configuration
  | .default => defaultConfiguration
  | .extended => extendedConfiguration

def Profile.lrWitness : Profile → Witness
  | .default => Pinned.Construction.defaultWitness
  | .extended => Pinned.Construction.extendedWitness

def Profile.firstWitness : Profile → Table.Construction.First.Witness
  | .default => Pinned.First.defaultWitness
  | .extended => Pinned.First.extendedWitness

noncomputable def Profile.lookaheadWitness : Profile → Table.Construction.Propagation.Witness
  | .default => Pinned.Lookahead.Default.graph
  | .extended => Pinned.Lookahead.Extended.graph

def Profile.actionWitness : Profile → ActionWitness
  | .default => Pinned.Actions.Default.witness
  | .extended => Pinned.Actions.Extended.witness

def Profile.replayInput : Profile → Replay.Input
  | .default => Normalized.defaultInput
  | .extended => Normalized.extendedInput

/-- Source construction and normalization evidence for a particular replay input.
The normalization image is checked on the exact ordered action rows after
the checked state permutation. Its target is the input that defines the policy. -/
structure ReplayLineage (profile : Profile) (input : Replay.Input) : Prop where
  grammar : (Source.readChunks Pinned.sourceChunks >>= (Table.elaborate · profile.configuration)) =
    .ok profile.grammar
  lr0 : Table.Construction.Exact profile.grammar profile.lrWitness
  first : Table.Construction.First.Exact profile.grammar profile.firstWitness
  lookahead : ∀ (address : Address) bit, profile.lookaheadWitness.contains address bit = true ↔
    Table.Construction.Lookahead.Derives profile.grammar profile.lrWitness profile.firstWitness address bit
  actions : Table.Construction.Actions.Exact profile.grammar profile.lrWitness
    profile.lookaheadWitness profile.actionWitness
  symbols : profile.actionWitness.symbols.toList = profile.normalized.symbols.toList
  normalization : ∃ (order : StateOrder) (resort : Resort.Order),
    order.Exact profile.actionWitness.rows.size ∧
    Discovery.Exact profile.grammar profile.lrWitness order resort.original ∧
    Resort.Exact resort profile.grammar (order.relabel profile.actionWitness.rows) input ∧
    profile.source.states.toList = resort.sorted.toRuntime.toList.take
      (Resort.cutoff (resort.auto profile.grammar (order.relabel profile.actionWitness.rows))
        (order.relabel profile.actionWitness.rows).size) ∧
    Image profile.grammar profile.actionWitness.symbols.toList (order.relabel profile.actionWitness.rows) input
  input_eq : input = profile.replayInput

/-- A bounded derivation of the complete token list, under the policy built
from the same normalized input that carries the source lineage. -/
def GrammarDerivation {T : Type} (profile : Profile) (capacity fuel : Nat)
    (tokens : List (Token T)) (eof : T) (trace : Trace T) : Prop :=
  ∃ input, ReplayLineage profile input ∧
    ∃ root bound, bound ≤ fuel ∧ Stream (input.policy profile.grammar) capacity eof tokens [] root trace bound ∧
      root.tree.yield = tokens

end Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
