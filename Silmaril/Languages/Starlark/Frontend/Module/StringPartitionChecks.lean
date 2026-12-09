module

public import Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks
import all Silmaril.Languages.Starlark.Frontend.Module.BoundMethodChecks

namespace Silmaril.Languages.Starlark.Frontend.Module

private def freshSource := setup ++
  "retained=[]\ndef needle():\n  alias.append(9)\n  items=['🙂']\n  retained.append(items)\n  return note(2,items[0])\n" ++
  "a=note(1,'é🙂雪').partition(needle())\nb='é🙂雪'.partition('🙂')\nc='é🙂雪'.rpartition('/')\nout={a:7}[b]"

public def stringPartitionControls : List MethodControl := [
  ⟨"string-partition-overlap-first-last", setup ++
    "out=7 if 'ababa'.partition('aba')==('','aba','ba') and 'ababa'.rpartition('aba')==('ab','aba','') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-utf8-cuts", setup ++
    "out=7 if 'é🙂雪🙂終'.partition('🙂')==('é','🙂','雪🙂終') and 'é🙂雪🙂終'.rpartition('🙂')==('é🙂雪','🙂','終') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-utf8-overlap", setup ++
    "out=7 if 'ééé'.partition('éé')==('','éé','é') and 'ééé'.rpartition('éé')==('é','éé','') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-whole-receiver", setup ++
    "out=7 if '雪'.partition('雪')==('','雪','') and '🙂'.rpartition('🙂')==('','🙂','') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-distinct-miss-slots", setup ++
    "out=7 if '雪'.partition('/')==('雪','','') and '雪'.rpartition('/')==('','','雪') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-empty-receiver", setup ++
    "out=7 if ''.partition('x')==('','','') and ''.rpartition('x')==('','','') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-unnormalized-unicode", setup ++
    "out=7 if 'é'.partition('é')==('é','','') and 'éé'.rpartition('é')==('é','é','') else 0",
    .ok 7, [7], 0⟩,
  ⟨"string-partition-saved-receivers-and-spreads", setup ++
    "def run():\n  current='aéaéz'\n  p=note(1,current).partition\n  r=note(2,current).rpartition\n" ++
    "  current='x'\n  first=p(*[note(3,'é')], **{})\n  last=r(note(4,'é'))\n" ++
    "  return 7 if first==('a','é','aéz') and last==('aéa','é','z') and current=='x' else 0\nout=run()",
    .ok 7, [7], 1234⟩,
  ⟨"string-partition-fresh-tuple-keys-and-effects", freshSource, .ok 7, [7,9], 12⟩,
  ⟨"string-partition-utf8-result-lengths", setup ++
    "parts='é🙂雪'.partition(note(1,'🙂'))\nout=len(parts[0])*10+len(parts[2])", .ok 23, [7], 1⟩,
  ⟨"string-partition-empty-separator-retains-edit", setup ++
    "def empty():\n  alias.append(31)\n  return note(2,'')\nout=note(1,'abc').partition(empty())",
    .error (.emptyPartitionSeparator .first), [7,31], 12⟩,
  ⟨"string-partition-last-empty-separator-empty-receiver", setup ++ "out=''.rpartition(note(1,''))",
    .error (.emptyPartitionSeparator .last), [7], 1⟩,
  ⟨"string-partition-nonstring-separator", setup ++ "out=note(1,'abc').partition(note(2,31))",
    .error (.partitionSeparatorType .first (int 31)), [7], 12⟩,
  ⟨"string-partition-tuple-separator", setup ++ "out='abc'.rpartition(note(1,('a','b')))",
    .error (.partitionSeparatorType .last (.tuple 0)), [7], 1⟩,
  ⟨"string-partition-missing-separator", setup ++ "out=note(1,'abc').rpartition()",
    .error (.arity (.partition .last) 0), [7], 1⟩,
  ⟨"string-partition-extra-before-empty-separator", setup ++
    "out=note(1,'abc').partition(note(2,''),note(3,0))", .error (.arity (.partition .first) 2), [7], 123⟩,
  ⟨"string-partition-keywords-before-arity", setup ++ "out='abc'.rpartition(31,note(1,0),x=note(2,7))",
    .error (.keyword (.partition .last)), [7], 12⟩,
  ⟨"string-partition-operand-error-before-dispatch", setup ++
    "out=note(1,'abc').partition(len(note(2,9)),note(3,0))", .error .argument, [7], 12⟩]

/-- Both interpreters reach indexing. Go partitions the isolated lead byte;
the checked raw receiver has no `partition` attribute. CPython indexes a code point. -/
public def partitionRawByteControl : MethodControl :=
  ⟨"string-partition-raw-byte-receiver", setup ++
    "out=7 if note(1,'é')[0].partition(note(2,'x'))[0]=='é' else 3",
    .error (.missingRawAttribute "partition" #[195]), [7], 1⟩

#guard stringPartitionControls.all runControl && runControl partitionRawByteControl

-- The argument allocates a list before the first method allocates its tuple.
-- Equal hit results and the no-match result occupy separate heap addresses.
#guard Id.run do
  let .ok (.ok published state) := runUtf8 freshSource.toUTF8 | return false
  let some (.tuple a) := published.exports.lookup "a" | return false
  let some (.tuple b) := published.exports.lookup "b" | return false
  let some (.tuple c) := published.exports.lookup "c" | return false
  let some (.list retained) := published.exports.lookup "retained" | return false
  let some ⟨.list [.list arg], _⟩ := state.heap[retained]? | return false
  let hit : Lists.Contents :=
    .tuple [.string "é", .string "🙂", .string "雪"]
      (some [.openTuple, .string "é", .string "🙂", .string "雪", .closeTuple])
  let miss : Lists.Contents :=
    .tuple [.string "", .string "", .string "é🙂雪"]
      (some [.openTuple, .string "", .string "", .string "é🙂雪", .closeTuple])
  arg < a && b == a + 1 && c == b + 1 &&
    (state.heap[a]?.map (·.contents)) == some hit && (state.heap[b]?.map (·.contents)) == some hit &&
    (state.heap[c]?.map (·.contents)) == some miss &&
    (state.heap[arg]?.map (·.contents)) == some (.list [.string "🙂"])

#guard ([.first, .last] : List Lists.StringPartition).all fun kind =>
  let select := s!"a='abc'.{kind.name}\n"
  match runtimeError (select ++ "out=[(a,)] == [(a,)]"), runtimeError (select ++ "out={(a,):1}") with
  | some (.comparisonType (.builtin (.stringPartition left a)) (.builtin (.stringPartition right b))),
      some (.unhashableKey (.tuple _)) => left == kind && right == kind && a == b
  | _, _ => false

end Silmaril.Languages.Starlark.Frontend.Module
