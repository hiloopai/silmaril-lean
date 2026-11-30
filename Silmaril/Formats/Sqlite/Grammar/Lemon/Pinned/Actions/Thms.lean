module
public import Silmaril.Formats.Lemon.Table.Construction.Actions.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Lookahead.Thms
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Default
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended

namespace Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions

open Silmaril.Formats.Lemon

public theorem default_actions :
    Table.Construction.Actions.Exact defaultGrammar Construction.defaultWitness
      Lookahead.Default.graph Default.witness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.default_actions

public theorem extended_actions :
    Table.Construction.Actions.Exact extendedGrammar Construction.extendedWitness
      Lookahead.Extended.graph Extended.witness :=
  Proofs.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.extended_actions

public theorem default_source_actions :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · defaultConfiguration)) = .ok g ∧
      Table.Construction.Exact g Construction.defaultWitness ∧
      Table.Construction.First.Exact g First.defaultWitness ∧
      (∀ address bit, Lookahead.Default.graph.contains address bit = true ↔
        Table.Construction.Lookahead.Derives g Construction.defaultWitness First.defaultWitness address bit) ∧
      Table.Construction.Actions.Exact g Construction.defaultWitness Lookahead.Default.graph Default.witness :=
  ⟨defaultGrammar, default_source, Construction.default_lr0, First.default_first,
    Lookahead.default_lookahead, default_actions⟩

public theorem extended_source_actions :
    ∃ g, (Source.readChunks sourceChunks >>= (Table.elaborate · extendedConfiguration)) = .ok g ∧
      Table.Construction.Exact g Construction.extendedWitness ∧
      Table.Construction.First.Exact g First.extendedWitness ∧
      (∀ address bit, Lookahead.Extended.graph.contains address bit = true ↔
        Table.Construction.Lookahead.Derives g Construction.extendedWitness First.extendedWitness address bit) ∧
      Table.Construction.Actions.Exact g Construction.extendedWitness Lookahead.Extended.graph Extended.witness :=
  ⟨extendedGrammar, extended_source, Construction.extended_lr0, First.extended_first,
    Lookahead.extended_lookahead, extended_actions⟩

end Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions
