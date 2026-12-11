module

public import Silmaril.Calculi.Forsp.Examples
import Silmaril.Calculi.Forsp.Thms
meta import Silmaril.Calculi.Forsp.Examples
meta import Silmaril.Calculi.Forsp.Storage
meta import Silmaril.Calculi.Forsp.Interaction

/-! # Executable regression cases for the Forsp machine -/

namespace Silmaril.Calculi.Forsp.Checks

open Examples
open Reference (Value)

/-- Reader-level cases also suitable for comparison with the C interpreter.
Expected stacks are top first and outputs are chronological. -/
public structure Case where
  name : String
  code : Value
  stack : List Value
  input : List Value := []
  output : List Value := []

private def test (name : String) (code stack : List Value) : Case :=
  { name, code := Obj.list code, stack }

private def word (x : String) : Value := .sym x
private def num (n : Int64) : Value := .data n
private def q (x : String) := quote (word x)
private def yes : Value := word "t"

public def cases : List Case :=
  let xs : Value := Obj.list [num 1]
  let cond := forceDef ++ conditional ++ push "if"
  let bad : Value := Obj.list [word "unbound"]
  let cell := [num 4, num 3, word "cons"]
  [test "all six tags"
    (quote .nil ++ [word "tag"] ++ q "x" ++ [word "tag", num 4, word "tag"] ++
      quote xs ++ [word "tag", .nil, word "tag"] ++ push "car" ++ [word "tag"])
    [num 5, num 4, num 3, num 2, num 1, num 0],
   test "reserved quote" ([num 3] ++ pop "quote" ++ q "z" ++ push "quote") [num 3, word "z"],
   test "symbol binding is passive" (q "absent" ++ pop "x" ++ [word "x"]) [word "absent"],
   test "raw list binding is passive" (quote bad ++ pop "x" ++ [word "x", word "car"])
     [word "unbound"],
   test "capture and restore"
     ([num 1] ++ pop "a" ++ define "f" ([word "a", num 7] ++ pop "a" ++ [word "a"]) ++
       [num 2] ++ pop "a" ++ [word "f", word "a"]) [num 2, num 7, num 1],
   test "shadow push" (define "push" [] ++ push "unbound") [word "unbound"],
   test "shadow pop" (define "pop" [] ++ [num 2] ++ pop "k") [word "k", num 2],
   test "force localizes primitive rebinding"
     (forceDef ++ [num 7] ++ pop "y" ++ [num 8] ++ q "y" ++ push "pop" ++
       [word "force", word "y"]) [num 7],
   test "primitive alias" (push "car" ++ pop "head" ++ cell ++ [word "head"]) [num 3],
   test "dotted cons" (cell ++ [word "cdr"]) [num 4],
   test "different cons cells" (cell ++ cell ++ [word "eq"]) [.nil],
   test "different static pairs" (quote xs ++ quote xs ++ [word "eq"]) [.nil],
   test "reuse static quote" (define "f" (quote xs) ++ [word "f", word "f", word "eq"]) [yes],
   test "allocate on each thunk" (define "f" [xs] ++ [word "f", word "f", word "eq"]) [.nil],
   test "aliased closure" (define "f" [] ++ push "f" ++ push "f" ++ [word "eq"]) [yes],
   test "aliased primitive" (push "eq" ++ push "eq" ++ [word "eq"]) [yes],
   test "cswap non-t" [num 1, word "cswap"] [],
   test "cswap t" ([num 1, num 2] ++ q "t" ++ [word "cswap"]) [num 1, num 2],
   test "first-class if true" (cond ++ [Obj.list (q "t"), xs, bad, word "endif"]) [num 1],
   test "first-class if false" (cond ++ [Obj.list (q "other"), bad, xs, word "endif"]) [num 1],
   test "stack snapshot" [num 1, num 2, word "stack", word "car"] [num 2, num 2, num 1],
   test "environment snapshot" ([num 3] ++ pop "x" ++ [word "env", word "car", word "car"])
     [word "x"],
   test "arithmetic order and coercion"
     ([num 9, num 2, word "-", num 3, word "*"] ++ q "z" ++ [num 6, word "-"])
     [num (-6), num 21],
   test "bit operations"
     [num 6, num 2, word "nand", num 1, num 4, word "<<", num 9, num 2, word ">>"]
     [num 2, num 16, num (-3)],
   { name := "object I/O", code := Obj.list [word "read", word "car", word "print",
       word "read", word "print"], stack := [], input := [xs, word "hello"],
     output := [num 1, word "hello"] },
   { name := "factorial", code := factorial 5, stack := [], output := [num 120] }]

private def passes (t : Case) : Bool :=
  let c := Reference.start t.code t.input
  let a := run Reference.rules Reference.handler 1000 c
  let b := runArray Reference.rules Reference.handler 1000 c
  let d := Id.run (runInteraction Reference.rules Reference.handler 1000 c)
  match a with
  | .done st =>
    st.stack == t.stack && st.world.output == t.output && st.world.input.isEmpty &&
      b == a && d == a
  | _ => false

#guard (cases.filter fun t => !passes t).map Case.name == []

/-! ## Errors and fuel boundaries -/

private def fault (body : Value) : Option (Fault String) :=
  match Reference.run 30 body with
  | .error e _ => some e
  | _ => none

#guard fault (Obj.list [word "force"]) == some (.unbound "force")
#guard fault (Obj.list [word "quote"]) == some .missingQuote
#guard fault (Obj.list (define "f" [word "quote"] ++ [word "f", num 1])) == some .missingQuote
#guard fault (.pair (num 1) (num 2)) == some .improperCode
#guard fault (.pair (word "quote") (num 2)) == some .improperCode
#guard fault (Obj.list [word "pop"]) == some .underflow
#guard fault (Obj.list [num 1, num 2, word "pop"]) == some .expectedSymbol
#guard fault (Obj.list [num 1, word "push"]) == some .expectedSymbol
#guard fault (Obj.list [num 1, word "car"]) == some .expectedPair
#guard fault (Obj.list (q "t" ++ [word "cswap"])) == some .underflow
#guard fault (Obj.list [word "read"]) == some (.primitive "end of input")

-- A bad tail fails only when reached. The previous print effect survives.
#guard match Reference.run 4 (.pair (num 9) (.pair (word "print") (num 1))) with
  | .error .improperCode st => st.world.output == [num 9]
  | _ => false

#guard match Reference.run 0 .nil, Reference.run 1 .nil with
  | .more _, .done _ => true
  | _, _ => false

#guard match Reference.run 606 (factorial 5), Reference.run 607 (factorial 5) with
  | .more _, .done _ => true
  | _, _ => false

-- Callable objects in instruction position are pushed. Only application
-- of a resolved value invokes a callable.
#guard match Reference.run 3 (Obj.list [.prim .print, .closure .nil []]) with
  | .done st => st.stack == [.closure .nil [], .prim .print]
  | _ => false

-- Open dispatch exposes the pending primitive and unconsumed code.
example (rest : Value) (st : Reference.State) :
    dispatch Reference.rules ⟨.force (.prim .print) rest, st, []⟩ =
      .request .print rest := rfl

-- A terminal fault is a local transition with its original store.
example (st : Reference.State) :
    dispatch Reference.rules ⟨.code (.sym "x"), st, []⟩ =
      .transition (.error .improperCode st) := rfl

/-! ## Higher-order primitives and external effects -/

namespace Host

-- Reserve none for quote. Even the source name "quote" is available.
private inductive Op where
  | tick | call | eval | cons | pop | trap
  deriving BEq

private abbrev Name := Option String
private abbrev Val := Obj Name Nat Op

private def lang : Rules Name Nat := { quote := none }
private def bindings : Env Name Nat Op :=
  [(some "quote", .prim .tick), (some "call", .prim .call), (some "eval", .prim .eval),
   (some "cons", .prim .cons), (some "pop", .prim .pop), (some "trap", .prim .trap)]

-- Count requests externally. The explicit world counts ticks only.
private def handler : HandlerM (StateM Nat) Name Nat Op (Env Name Nat Op) (List Val) Nat :=
  fun p st => do
    modify (· + 1)
    match p, st.stack with
    | .tick, _ => return (.next, { st with world := st.world + 1 })
    | .call, v :: vs => return (.force v, { st with stack := vs })
    | .eval, v :: vs => return (.compute v, { st with stack := vs })
    | .cons, a :: b :: vs => return (.next, { st with stack := .pair a b :: vs })
    | .pop, _ => return popName st
    | .trap, _ => return (.fail (.primitive "trap"), { st with world := 42 })
    | _, _ => return (.fail .underflow, st)

private def cmd (x : String) : Val := .sym (some x)

-- Construct (7 quote x pop x tick) as raw code at run time. Bind x locally.
-- Then explicitly force a literal primitive, with no name lookup.
private def dynamic : ListConfig Name Nat Op Nat :=
  let tail := Obj.list [.sym none, cmd "x", cmd "pop", cmd "x", cmd "quote"]
  .start (Obj.list [.sym none, tail, .data 7, cmd "cons", cmd "eval",
    .prim .tick, cmd "call"]) bindings [] 0

#guard match (runM lang handler 40 dynamic).run 0 with
  | (.done st, 6) => st.env == bindings && st.stack == [.data 7] && st.world == 2
  | _ => false

#guard Id.run ((runM lang handler 40 dynamic).run 0) ==
  Id.run ((runInteraction lang handler 40 dynamic).run 0)

#guard match (runM lang handler 10 (.start (Obj.list [cmd "trap"]) bindings [] 0)).run 0 with
  | (.error (.primitive "trap") st, 1) => st.world == 42
  | _ => false

end Host
end Silmaril.Calculi.Forsp.Checks
