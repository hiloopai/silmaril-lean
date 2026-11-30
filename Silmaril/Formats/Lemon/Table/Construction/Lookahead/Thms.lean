module
public import Silmaril.Formats.Lemon.Table.Construction.Lookahead.Defs
public import Silmaril.Formats.Lemon.Table.Construction.First.Thms
public import Silmaril.Formats.Lemon.Table.Construction.Propagation.Thms
public import Silmaril.Formats.Lemon.Table.Construction.Witness.Thms
import Silmaril.Proofs.Formats.Lemon.Construction.Lookahead

namespace Silmaril.Formats.Lemon.Table.Construction.Lookahead

open Propagation (Address)

public theorem suffix_source_facts {g : Grammar} {first : First.Witness}
    (exact : First.Exact g first) {i : Dotted} {rule : Production} {name : String}
    (atRule : i.production g = some rule) (atSlot : rule.rhs[i.dot]? = some (.nonterminal name)) :
    ∃ suffix, suffixOf g first i = some suffix ∧
      (suffix.nullable = true ↔ First.NullableSuffix g (rule.rhs.toList.drop (i.dot + 1))) ∧
      ∀ bit, suffix.seeds.testBit bit = true ↔ ∃ token, tokenIndex g token = some bit ∧
        First.DerivesSuffix g (rule.rhs.toList.drop (i.dot + 1)) token :=
  Proofs.Formats.Lemon.Construction.Lookahead.suffix_source_facts exact atRule atSlot

/-- Connect a closed, ranked propagation witness to the graph determined
by the source grammar's slots and the LR(0) rows. -/
public theorem exact_of_checks {g : Grammar} {lr : Witness} {first : First.Witness} {cache : Index}
    {graph : Propagation.Witness} (size : graph.rowCount = lr.rowCount)
    (items : checkItems g lr first cache 0 lr.rowCount = true)
    (suffixes : checkSuffixes g first cache 0 g.rules.size = true)
    (links : checkLinks lr (cache.tables lr.rowCount g.rules.size) graph 0 graph.rowCount = true)
    (propagation : Propagation.checkRows graph 0 graph.rowCount = true) (a : Address) (bit : Nat) :
    graph.contains a bit = true ↔ Derives g lr first a bit :=
  Proofs.Formats.Lemon.Construction.Lookahead.exact_of_checks size items suffixes links
    propagation a bit

public theorem checkItems_append {g : Grammar} {lr : Witness} {first : First.Witness}
    {cache : Index} {start left right : Nat}
    (firstPart : checkItems g lr first cache start left = true)
    (lastPart : checkItems g lr first cache (start + left) right = true) :
    checkItems g lr first cache start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.Lookahead.checkItems_append firstPart lastPart

public theorem checkSuffixes_append {g : Grammar} {first : First.Witness}
    {cache : Index} {start left right : Nat}
    (firstPart : checkSuffixes g first cache start left = true)
    (lastPart : checkSuffixes g first cache (start + left) right = true) :
    checkSuffixes g first cache start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.Lookahead.checkSuffixes_append firstPart lastPart

public theorem checkLinks_append {lr : Witness} {tables : Tables}
    {graph : Propagation.Witness} {start left right : Nat}
    (firstPart : checkLinks lr tables graph start left = true)
    (lastPart : checkLinks lr tables graph (start + left) right = true) :
    checkLinks lr tables graph start (left + right) = true :=
  Proofs.Formats.Lemon.Construction.Lookahead.checkLinks_append firstPart lastPart

end Silmaril.Formats.Lemon.Table.Construction.Lookahead
