module
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows0
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows4
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows8
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows12
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows16
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows20
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.Rows24
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States0
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States4
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States8
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States12
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States16
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States20
import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended.States24
import all Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Defs
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned.Actions.Extended
public import Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
public import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Rows
meta import Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Reduction

namespace Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended

open Silmaril.Formats.Lemon.Table.Runtime.Normalization
open Silmaril.Formats.Sqlite.Grammar.Lemon.Pinned
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized
open Silmaril.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
open Silmaril.Formats.Sqlite.Grammar.Lemon.Emitted
open Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

private theorem appendRow {n : Nat}
    (earlier : checkBlocks extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput n = true)
    (last : checkRange extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput (32 * n) 32 = true) :
    checkBlocks extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput (n + 1) = true :=
  Bool.and_eq_true_iff.mpr ⟨earlier, last⟩

private theorem rowBlocks : checkBlocks extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput 28 = true := by
  have through1 := appendRow (n := 0) rfl row0
  have through2 := appendRow through1 row1
  have through3 := appendRow through2 row2
  have through4 := appendRow through3 row3
  have through5 := appendRow through4 row4
  have through6 := appendRow through5 row5
  have through7 := appendRow through6 row6
  have through8 := appendRow through7 row7
  have through9 := appendRow through8 row8
  have through10 := appendRow through9 row9
  have through11 := appendRow through10 row10
  have through12 := appendRow through11 row11
  have through13 := appendRow through12 row12
  have through14 := appendRow through13 row13
  have through15 := appendRow through14 row14
  have through16 := appendRow through15 row15
  have through17 := appendRow through16 row16
  have through18 := appendRow through17 row17
  have through19 := appendRow through18 row18
  have through20 := appendRow through19 row19
  have through21 := appendRow through20 row20
  have through22 := appendRow through21 row21
  have through23 := appendRow through22 row22
  have through24 := appendRow through23 row23
  have through25 := appendRow through24 row24
  have through26 := appendRow through25 row25
  have through27 := appendRow through26 row26
  have through28 := appendRow through27 row27
  exact through28

private theorem appendSorted {n : Nat}
    (earlier : resort.checkBlocks extendedGrammar (order.relabel Actions.Extended.rows) extendedInput n = true)
    (last : resort.checkRange extendedGrammar (order.relabel Actions.Extended.rows) extendedInput (32 * n) 32 = true) :
    resort.checkBlocks extendedGrammar (order.relabel Actions.Extended.rows) extendedInput (n + 1) = true :=
  Bool.and_eq_true_iff.mpr ⟨earlier, last⟩

private theorem sortedBlocks : resort.checkBlocks extendedGrammar (order.relabel Actions.Extended.rows) extendedInput 28 = true := by
  have through1 := appendSorted (n := 0) rfl sorted0
  have through2 := appendSorted through1 sorted1
  have through3 := appendSorted through2 sorted2
  have through4 := appendSorted through3 sorted3
  have through5 := appendSorted through4 sorted4
  have through6 := appendSorted through5 sorted5
  have through7 := appendSorted through6 sorted6
  have through8 := appendSorted through7 sorted7
  have through9 := appendSorted through8 sorted8
  have through10 := appendSorted through9 sorted9
  have through11 := appendSorted through10 sorted10
  have through12 := appendSorted through11 sorted11
  have through13 := appendSorted through12 sorted12
  have through14 := appendSorted through13 sorted13
  have through15 := appendSorted through14 sorted14
  have through16 := appendSorted through15 sorted15
  have through17 := appendSorted through16 sorted16
  have through18 := appendSorted through17 sorted17
  have through19 := appendSorted through18 sorted18
  have through20 := appendSorted through19 sorted19
  have through21 := appendSorted through20 sorted20
  have through22 := appendSorted through21 sorted21
  have through23 := appendSorted through22 sorted22
  have through24 := appendSorted through23 sorted23
  have through25 := appendSorted through24 sorted24
  have through26 := appendSorted through25 sorted25
  have through27 := appendSorted through26 sorted26
  have through28 := appendSorted through27 sorted27
  exact through28

private theorem appendOrder {n : Nat}
    (earlier : order.checkBlocks Actions.Extended.witness.rowCount n = true)
    (last : order.checkRange Actions.Extended.witness.rowCount (32 * n) 32 = true) :
    order.checkBlocks Actions.Extended.witness.rowCount (n + 1) = true :=
  Bool.and_eq_true_iff.mpr ⟨earlier, last⟩

private theorem orderBlocks : order.checkBlocks Actions.Extended.witness.rowCount 28 = true := by
  have through1 := appendOrder (n := 0) rfl order0
  have through2 := appendOrder through1 order1
  have through3 := appendOrder through2 order2
  have through4 := appendOrder through3 order3
  have through5 := appendOrder through4 order4
  have through6 := appendOrder through5 order5
  have through7 := appendOrder through6 order6
  have through8 := appendOrder through7 order7
  have through9 := appendOrder through8 order8
  have through10 := appendOrder through9 order9
  have through11 := appendOrder through10 order10
  have through12 := appendOrder through11 order11
  have through13 := appendOrder through12 order12
  have through14 := appendOrder through13 order13
  have through15 := appendOrder through14 order14
  have through16 := appendOrder through15 order15
  have through17 := appendOrder through16 order16
  have through18 := appendOrder through17 order17
  have through19 := appendOrder through18 order18
  have through20 := appendOrder through19 order19
  have through21 := appendOrder through20 order20
  have through22 := appendOrder through21 order21
  have through23 := appendOrder through22 order22
  have through24 := appendOrder through23 order23
  have through25 := appendOrder through24 order24
  have through26 := appendOrder through25 order25
  have through27 := appendOrder through26 order26
  have through28 := appendOrder through27 order27
  exact through28

private theorem runtime_size : (order.relabel Actions.Extended.rows).size = 879 := by
  change (order.toSource.map _).size = _
  rw [Array.size_map]
  rfl

private theorem image_shape : checkShape (order.relabel Actions.Extended.rows).size Actions.Extended.symbols extendedInput = true := by
  rw [runtime_size]
  replay_normalized

public theorem image : Image extendedGrammar Actions.Extended.symbols (order.relabel Actions.Extended.rows) extendedInput :=
  Image.of_check image_shape (by replay_normalized) (count := 28)
    (by rw [runtime_size]; decide) rowBlocks

public theorem ranking : Resort.Exact resort extendedGrammar (order.relabel Actions.Extended.rows) extendedInput :=
  Resort.Exact.of_check (by replay_normalized) (count := 28) (by rw [runtime_size]; decide) sortedBlocks

public theorem numbering : order.Exact Actions.Extended.rows.size := by
  change order.Exact Actions.Extended.witness.rows.size
  rw [Silmaril.Formats.Lemon.Table.Construction.Actions.ActionWitness.rows, Array.size_ofFn]
  exact StateOrder.Exact.of_blocks (by replay_normalized) (count := 28)
    (by decide +kernel) orderBlocks

public theorem symbols_eq : Actions.Extended.symbols = profile.normalized.symbols.toList := by
  replay_normalized

end Silmaril.Proofs.Formats.Sqlite.Grammar.Lemon.Normalized.Logical.Extended
