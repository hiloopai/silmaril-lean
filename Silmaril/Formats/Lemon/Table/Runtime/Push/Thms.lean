module
public import Silmaril.Formats.Lemon.Table.Runtime.Push.Defs

namespace Silmaril.Formats.Lemon.Table.Runtime

open Silmaril.Formats.Lemon.Runtime (Decision Entry Feed Handler Input Machine)

variable {T V C A W O : Type}

public theorem PushTable.terminal_shiftReduce (table : PushTable) (state : Nat) (name : String)
    (payload : T) (rule : RuleId) (known : table.tables.codes.contains (.terminal (.token name)) = true)
    (hit : table.tables.terminal (.state state) (.token name) = some (.shiftReduce rule)) :
    table.decide (.lookup (.state state)) (terminalInput name payload) = .shift (.lookup (.pending rule)) := by
  simp [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey, terminalInput, known, hit]

/-- The planned reduction can run on the next push, with that push's original input. -/
public theorem PushTable.pending_reduce (table : PushTable) (key : Lookahead) (payload : T)
    (rule : RuleId) (production : Production) (known : table.tables.codes.contains (.terminal key) = true)
    (shape : table.productions[rule]? = some production) :
    let input := match key with | .eof => .eof payload | .token name => terminalInput name payload
    table.decide (.lookup (.pending rule)) input = .reduce rule production.rhs.size := by
  cases key <;> simp_all [PushTable.decide, PushTable.queries, PushQueries.decide, PushQueries.decideKey, terminalInput, Tables.terminal, terminalLookup]

/-- A compressed nonterminal goto schedules its reduction inside the current push. -/
public theorem PushTable.goto_reduce (table : PushTable) (state : Nat) (rule next : RuleId)
    (production : Production) (shape : table.productions[rule]? = some production)
    (hit : table.tables.goto state production.lhs = some (.reduce next)) :
    table.goto rule (.lookup (.state state)) = .lookup (.pending next) := by
  simp [PushTable.goto, PushTable.queries, PushQueries.goto, PushQueries.gotoLhs, shape, hit]

/-- A terminal shift-reduce returns a shift trace, storing the original major and minor. -/
public theorem PushTable.feed_shiftReduce (table : PushTable) (shiftValue : T → V)
    (handler : Handler C A PushControl Key RuleId T V W O) (capacity : Nat) (context : C)
    (extra : A) (world : W) (stack : List (Entry PushControl Key V)) (state : Nat)
    (name : String) (payload : T) (rule : RuleId)
    (top : (table.machine shiftValue).top stack = .lookup (.state state))
    (known : table.tables.codes.contains (.terminal (.token name)) = true)
    (hit : table.tables.terminal (.state state) (.token name) = some (.shiftReduce rule))
    (room : stack.length + 1 < capacity) :
    Feed (table.machine shiftValue) handler capacity context extra (terminalInput name payload)
      stack world
      (⟨.lookup (.pending rule), .terminal (.token name), shiftValue payload⟩ :: stack)
      world [.shift (.terminal (.token name))] :=
  .shift rfl room (by rw [top]; exact table.terminal_shiftReduce state name payload rule known hit)

end Silmaril.Formats.Lemon.Table.Runtime
