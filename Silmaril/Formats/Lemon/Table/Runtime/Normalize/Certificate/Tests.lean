module
import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Thms
import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Resort.Thms

namespace Silmaril.Formats.Lemon.Table.Runtime.Normalization

open Silmaril.Formats.Lemon.Semantics.Replay (Input StateRow)

private def start : RuleId := ⟨0⟩
private def expression : RuleId := ⟨1⟩
private def term : RuleId := ⟨2⟩

private def grammar : Grammar :=
  ⟨"start",
    #[⟨start, "start", #[.nonterminal "expr"], none, false⟩,
      ⟨expression, "expr", #[.nonterminal "term"], none, false⟩,
      ⟨term, "term", #[.terminal "NAME"], none, true⟩],
    ["NAME"], [], [], none⟩

private def symbols : List Key :=
  [.terminal .eof, .terminal (.token "NAME"), .nonterminal "start",
    .nonterminal "expr", .nonterminal "term"]

private def logical : Array (List LogicalCell) :=
  #[[(.terminal (.token "NAME"), .shift 1), (.nonterminal "start", .accept),
      (.nonterminal "expr", .shift 3), (.nonterminal "term", .shift 2)],
    [(.terminal .eof, .reduce term)],
    [(.terminal .eof, .reduce expression)],
    [(.terminal .eof, .reduce start)]]

private def sparse : Input where
  limit := 10
  states := #[#[
    some ⟨[(.token "NAME", .shiftReduce term)], .error,
      [("start", .accept), ("expr", .shift 3), ("term", .shift 3)]⟩,
    none, none, some ⟨[(.eof, .reduce start)], .error, []⟩]]
  incoming := #[]
  folds := [((.lookup (.state 0), "term"), [⟨expression, "expr"⟩])]

private def swapped : StateOrder := ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩

example : swapped.Exact logical.size := StateOrder.Exact.of_check (by decide +kernel)

example : (swapped.relabel logical)[0]?.map (·.head?) =
    some (some (.terminal (.token "NAME"), .shift 2)) := by decide +kernel

example : Image grammar symbols logical sparse :=
  Image.of_check (by decide) (by decide) (count := 1) (by decide) (by decide +kernel)

example : checkRange grammar symbols logical {sparse with folds := []} 0 4 = false :=
  by decide +kernel

private def resort : Resort.Order :=
  ⟨⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩, #[0, 3]⟩

example : Resort.Exact resort grammar logical sparse :=
  Resort.Exact.of_check (by decide +kernel) (count := 1) (by decide) (by decide +kernel)

example :
    ({resort with sorted := ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩} : Resort.Order).checkRange
      grammar logical sparse 0 4 = false := by decide +kernel

private def tied : List LogicalCell :=
  [(.terminal .eof, .reduce start), (.terminal (.token "A"), .reduce term),
    (.terminal (.token "B"), .reduce expression), (.terminal (.token "C"), .reduce term),
    (.terminal (.token "D"), .reduce expression)]

example : defaultChoice grammar tied = some term := by decide

example : defaultChoice {grammar with wildcard := some "ANY"}
    ((.terminal (.token "ANY"), .shift 0) :: tied) = none := by decide

end Silmaril.Formats.Lemon.Table.Runtime.Normalization
