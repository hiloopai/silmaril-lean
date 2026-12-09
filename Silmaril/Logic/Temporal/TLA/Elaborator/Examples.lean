module

import all Silmaril.Logic.Temporal.TLA.Elaborator.Defs
import Silmaril.Logic.Temporal.TLA.Elaborator.Thms
import Silmaril.Logic.Temporal.TLA.Kernel.Thms

/-! Handwritten surface trees for the pinned Quint exports and additional checks.
`import all` permits kernel reduction of the elaborator for these closed tests. -/

namespace Silmaril.Logic.Temporal.TLA.Elaborator.Examples

open Surface (Expr Ident Module ModuleUnit)

private def ref (name : Ident) : Expr := .ref (.operator (.ident name)) [] []
private def nat (n : Nat) : Expr := .literal (.natural n)
private def bin (op : String) (lhs rhs : Expr) : Expr := .infix (.symbol op) lhs rhs
private def prime (expr : Expr) : Expr := .postfix .prime expr
private def defn (name : Ident) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name []) body)

private def diagnostic {α : Type} : Except Diagnostic α → Option Diagnostic
  | .error e => some e
  | .ok _ => none

private def exports : List StandardModule := [.integers, .sequences, .finiteSets, .tlc, .apalache, .variants]

private def observe {signature : Signature} {Node : Type}
    (checked : Except Diagnostic (CheckedModule signature)) (domain : Kernel.Bounded signature.scope Node)
    (init step : Ident) : Option (List Node × List (Node × Node)) :=
  (do
    let checked ← checked
    let init ← checked.statePredicate init
    let step ← checked.stepPredicate step
    return (domain.initials signature.noRigid init, domain.transitions signature.noRigid step)).toOption

private def intState (signature : Signature) (value : Ident → Int) : Kernel.State signature.scope
  | .int, name => value name.val
  | .bool, _ => false

namespace BoundedCounter

private def source : Module where
  name := "BoundedCounter"
  extendsModules := ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"]
  units :=
    [ .variables ["n"],
      defn "step" (bin "/\\" (bin "<" (ref "n") (nat 2))
        (bin ":=" (prime (ref "n")) (bin "+" (ref "n") (nat 1)))),
      defn "init" (bin "=" (ref "n") (nat 0)),
      defn "q_init" (ref "init"), defn "q_step" (ref "step") ]

private def signature : Signature := [("n", .int)]
private def state (n : Int) : Kernel.State signature.scope := intState signature (fun _ => n)
private def domain : Kernel.Bounded signature.scope Int := ⟨[0, 1, 2], state⟩
private def checked := elaborate exports signature source

example : observe checked domain "q_init" "q_step" = some ([0], [(0, 1), (1, 2)]) := by decide

example (n : Int) :
    (match checked.bind (·.stateDenotation "q_init") with
     | .ok init => init.eval signature.noRigid (state n)
     | .error _ => False) ↔ n = 0 := Iff.rfl

example (n m : Int) :
    (match checked >>= (·.actionDenotation "q_step") with
     | .ok step => step signature.noRigid (state n) (state m)
     | .error _ => False) ↔ n < 2 ∧ m = n + 1 := Iff.rfl

-- The computed lists agree with the elaborated General TLA denotations on the given domain.
example (n m : Int) :
    (n ∈ [0] ↔ n ∈ domain.states ∧ n = 0) ∧
    ((n, m) ∈ [(0, 1), (1, 2)] ↔ n ∈ domain.states ∧ m ∈ domain.states ∧ n < 2 ∧ m = n + 1) := by
  have initial := domain.mem_initials signature.noRigid
    ((checked >>= (·.statePredicate "q_init")).toOption.get (by decide)) n
  have transition := domain.mem_transitions signature.noRigid
    ((checked >>= (·.stepPredicate "q_step")).toOption.get (by decide)) n m
  exact ⟨initial, transition⟩

end BoundedCounter

namespace BitPair

private def source : Module where
  name := "BitPair"
  extendsModules := ["Integers", "Sequences", "FiniteSets", "TLC", "Apalache", "Variants"]
  units :=
    [ .variables ["x"], .variables ["y"],
      defn "init" (bin "/\\" (bin "=" (ref "x") (nat 0)) (bin "=" (ref "y") (nat 1))),
      defn "step" (.rigidQuant .exists (.bounded [⟨.names ["flip"], .setEnum [ref "FALSE", ref "TRUE"]⟩])
        (bin "/\\" (bin ":=" (prime (ref "x")) (ref "y"))
          (bin ":=" (prime (ref "y")) (.ifThenElse (ref "flip") (bin "-" (nat 1) (ref "x")) (ref "x"))))),
      defn "q_init" (ref "init"), defn "q_step" (ref "step") ]

private def signature : Signature := [("x", .int), ("y", .int)]
private def state (point : Int × Int) : Kernel.State signature.scope :=
  intState signature (fun name => if name == "x" then point.1 else point.2)
private def domain : Kernel.Bounded signature.scope (Int × Int) :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], state⟩
private def checked := elaborate exports signature source

example : observe checked domain "q_init" "q_step" = some
    ([(0, 1)],
     [((0, 0), (0, 0)), ((0, 0), (0, 1)),
      ((0, 1), (1, 0)), ((0, 1), (1, 1)),
      ((1, 0), (0, 0)), ((1, 0), (0, 1)),
      ((1, 1), (1, 0)), ((1, 1), (1, 1))]) := by decide

-- Both right-hand sides use the source, for arbitrary integers as well as bits.
example (x y x' y' : Int) :
    (match checked >>= (·.actionDenotation "q_step") with
     | .ok step => step signature.noRigid (state (x, y)) (state (x', y'))
     | .error _ => False) ↔ x' = y ∧ (y' = x ∨ y' = 1 - x) := by
  change (∃ flip ∈ [false, true], x' = y ∧ y' = (if flip = true then 1 - x else x)) ↔ _
  constructor
  · rintro ⟨flip, _, hx, hy⟩
    cases flip
    · exact ⟨hx, .inl hy⟩
    · exact ⟨hx, .inr hy⟩
  · rintro ⟨hx, hy | hy⟩
    · exact ⟨false, by simp, hx, hy⟩
    · exact ⟨true, by simp, hx, hy⟩

end BitPair

namespace Toggle

-- This module uses Boolean variables and primes a whole state-level alias.
private def source : Module := ⟨"Toggle", [],
  [ .variables ["flag", "other"],
    defn "Init" (.prefix .negation (ref "flag")),
    defn "View" (.ifThenElse (ref "flag") (ref "FALSE") (ref "TRUE")),
    defn "Next" (bin "=" (prime (ref "View")) (ref "flag")) ]⟩

private def signature : Signature := [("flag", .bool), ("other", .bool)]
private def state (point : Bool × Bool) : Kernel.State signature.scope
  | .bool, name => if name.val == "flag" then point.1 else point.2
  | .int, _ => (0 : Int)
private def domain : Kernel.Bounded signature.scope (Bool × Bool) :=
  ⟨[(false, false), (false, true), (true, false), (true, true)], state⟩

-- The other variable is free at each successor.
example : observe (elaborate [] signature source) domain "Init" "Next" = some
    ([(false, false), (false, true)],
     [((false, false), (true, false)), ((false, false), (true, true)),
      ((false, true), (true, false)), ((false, true), (true, true)),
      ((true, false), (false, false)), ((true, false), (false, true)),
      ((true, true), (false, false)), ((true, true), (false, true))]) := by decide

end Toggle

namespace FirstOrder

/-! First-order definitions: calls with constant and state actuals, the
substitution property of primes, capture avoidance, and the refusals that remain. -/

private def call (name : Ident) (actuals : List Expr) : Expr :=
  .ref (.operator (.ident name)) (actuals.map .expr) []
private def param (name : Ident) (parameters : List Ident) (body : Expr) : ModuleUnit :=
  .definition (.operator .ordinary (.ident name (parameters.map (.ident · 0))) body)
private def exists1 (name : Ident) (value : Nat) (body : Expr) : Expr :=
  .rigidQuant .exists (.bounded [⟨.names [name], .setEnum [nat value]⟩]) body

private def signature : Signature := [("x", .int), ("y", .int)]
private def state (point : Int × Int) : Kernel.State signature.scope :=
  intState signature (fun name => if name == "x" then point.1 else point.2)
private def domain : Kernel.Bounded signature.scope (Int × Int) :=
  ⟨[(0, 0), (0, 1), (1, 0), (1, 1)], state⟩

/-- `move(u, v) == x = u /\ x' := v /\ y' := y` and `at(a, b) == x = a /\ y = b`,
then `units`. -/
private def check (units : List ModuleUnit) : Except Diagnostic (CheckedModule signature) :=
  elaborate exports signature ⟨"FirstOrder", ["Integers", "Apalache"],
    [ .variables ["x", "y"],
      param "move" ["u", "v"] (bin "/\\" (bin "/\\" (bin "=" (ref "x") (ref "u"))
        (bin ":=" (prime (ref "x")) (ref "v"))) (bin ":=" (prime (ref "y")) (ref "y"))),
      param "at" ["a", "b"] (bin "/\\" (bin "=" (ref "x") (ref "a")) (bin "=" (ref "y") (ref "b"))) ] ++ units⟩

-- Constant and state actuals: `move(1, y)` reads `y` at the source.
example : observe (check [defn "init" (call "at" [nat 0, nat 0]),
      defn "step" (bin "\\/" (call "move" [nat 0, nat 1]) (call "move" [nat 1, ref "y"]))])
    domain "init" "step" =
    some ([(0, 0)], [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((1, 0), (0, 0)), ((1, 1), (1, 1))]) := by
  decide

-- A primed parameter primes its state actual: `bump(x)` is `x' = x + 1`, not `x' = x(source) + 1`
-- read as a constant.
example : observe (check [param "bump" ["a"] (bin "=" (prime (ref "a")) (bin "+" (ref "a") (nat 1))),
      defn "init" (ref "TRUE"), defn "step" (call "bump" [ref "x"])]) domain "init" "step" =
    some ([(0, 0), (0, 1), (1, 0), (1, 1)],
      [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 1))]) := by
  decide

-- No capture: in `\E k \in {2} : g(k)`, the actual `k` is the caller's, and the body's
-- `\E k \in {1} : k = a` binds its own `k`. A capturing rewrite would give `k = k`, true.
example : observe (check [param "g" ["a"] (exists1 "k" 1 (bin "=" (ref "k") (ref "a"))),
      defn "init" (exists1 "k" 2 (call "g" [ref "k"])), defn "step" (ref "TRUE")]) domain "init" "step" =
    some ([], [((0, 0), (0, 0)), ((0, 0), (0, 1)), ((0, 0), (1, 0)), ((0, 0), (1, 1)),
      ((0, 1), (0, 0)), ((0, 1), (0, 1)), ((0, 1), (1, 0)), ((0, 1), (1, 1)),
      ((1, 0), (0, 0)), ((1, 0), (0, 1)), ((1, 0), (1, 0)), ((1, 0), (1, 1)),
      ((1, 1), (0, 0)), ((1, 1), (0, 1)), ((1, 1), (1, 0)), ((1, 1), (1, 1))]) := by
  decide

-- Level: an action-level actual is rejected, and so is a prime on an action-level call.
example : diagnostic (check [defn "P" (call "move" [nat 0, prime (ref "x")])]) =
    some (.inDefinition "P" (.actionArgument "move")) := by decide
example : diagnostic (check [defn "P" (.postfix .prime (call "move" [nat 0, nat 1]))]) =
    some (.inDefinition "P" .primeOfAction) := by decide
-- Arity: calls must supply exactly the declared parameters, and a parameterized
-- operator is neither a value nor a selectable operator.
example : diagnostic (check [defn "P" (call "move" [nat 0])]) =
    some (.inDefinition "P" (.arityMismatch "move" 2 1)) := by decide
example : diagnostic (check [defn "P" (ref "move")]) =
    some (.inDefinition "P" (.arityMismatch "move" 2 0)) := by decide
example : diagnostic (check [] >>= (·.stepPredicate "move")) = some (.arityMismatch "move" 2 0) := by decide
-- Scope: a body sees its parameters and earlier declarations only, so recursion and
-- forward references do not resolve, and parameters are not visible afterwards.
example : diagnostic (check [param "r" ["a"] (call "r" [ref "a"])]) =
    some (.inDefinition "r" (.unknownName "r")) := by decide
example : diagnostic (check [param "P" ["a"] (call "Later" [ref "a"]), param "Later" ["b"] (ref "b")]) =
    some (.inDefinition "P" (.unknownName "Later")) := by decide
example : diagnostic (check [param "P" ["a"] (ref "a"), defn "Q" (bin "=" (ref "a") (nat 0))]) =
    some (.inDefinition "Q" (.unknownName "a")) := by decide
example : diagnostic (check [param "P" ["x"] (ref "x")]) = some (.conflictingName "x") := by decide
example : diagnostic (check [param "P" ["a", "a"] (ref "a")]) = some (.conflictingName "a") := by decide
example : diagnostic (check [param "P" ["P"] (ref "P")]) = some (.conflictingName "P") := by decide
-- Sorts: an actual of the wrong sort fails inside the callee, and an unused definition
-- whose body has no sorting is rejected when declared.
example : diagnostic (check [defn "P" (call "at" [ref "TRUE", nat 0])]) =
    some (.inDefinition "P" (.inDefinition "at" (.typeMismatch .int .bool))) := by decide
example : diagnostic (check [param "P" ["a"] (bin "+" (ref "a") (ref "TRUE"))]) =
    some (.inDefinition "P" (.typeMismatch .int .bool)) := by decide
-- Only first-order expression actuals. Above `maxParameters` parameters, only bodies
-- in the inferred fragment (no calls; see "More than `maxParameters` parameters" below).
example : diagnostic (check [defn "P" (.ref (.operator (.ident "at")) [.lambda ["z"] (ref "z"), .expr (nat 0)] [])]) =
    some (.inDefinition "P" (.unsupportedExpression "operator or LAMBDA argument")) := by decide
example : diagnostic (check [param "P" ["a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "a9"]
      (call "at" [ref "a1", ref "a2"])]) =
    some (.unsupportedDeclaration "definition with more than 8 parameters") := by decide

/-! #### More than `maxParameters` parameters

Sorts inferred by `SortConstraints.solve` admit wide definitions in the inferred
fragment. -/

private def wideParameters : List Ident := ["a1", "a2", "a3", "a4", "a5", "a6", "a7", "a8", "g", "h"]
private def sum : List Expr → Expr
  | [] => nat 0
  | [e] => e
  | e :: rest => bin "+" e (sum rest)

/-- `wide(a1, ..., a8, g, h) == g = h /\ h /\ x' = a1 + ... + a7 /\ y' = a8`. Ten
parameters; `g` and `h` are Boolean, so the all-`Int` sorting fails. `h` is
fixed by its use as a conjunct, and `g` by `g = h`. -/
private def wide : ModuleUnit :=
  param "wide" wideParameters (.junction .conjunction
    [ bin "=" (ref "g") (ref "h"), ref "h",
      bin "=" (prime (ref "x")) (sum ((wideParameters.take 7).map ref)),
      bin "=" (prime (ref "y")) (ref "a8") ])

private def wideCall (ints : List Expr) (g h : Expr) : Expr := call "wide" (ints ++ [g, h])
private def zeros (n : Nat) : List Expr := List.replicate n (nat 0)

-- Ten parameters with constant and state actuals: `x' = 1` and `y' = y`.
example : observe (check [wide, defn "init" (ref "TRUE"),
      defn "step" (wideCall (zeros 6 ++ [nat 1, ref "y"]) (ref "TRUE") (ref "TRUE"))]) domain "init" "step" =
    some ([(0, 0), (0, 1), (1, 0), (1, 1)],
      [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((1, 0), (1, 0)), ((1, 1), (1, 1))]) := by decide
-- A false Boolean actual disables every step.
example : observe (check [wide, defn "init" (ref "TRUE"),
      defn "step" (wideCall (zeros 8) (ref "FALSE") (ref "FALSE"))]) domain "init" "step" =
    some ([(0, 0), (0, 1), (1, 0), (1, 1)], []) := by decide
-- Twelve parameters, ten of them unused: free parameters are `Int`, and the body is still checked.
example : (check [param "loose" ["b1", "b2", "b3", "b4", "b5", "b6", "b7", "b8", "b9", "b10", "b11", "b12"]
      (bin "=" (ref "b1") (ref "b12")), defn "P" (call "loose" (zeros 12))]).toOption.isSome := by decide

-- Sorts shared through nested expressions (the projection of `SortInference.Examples.nested`
-- onto parameters `g`, `h`, `a1`, `a2`, `a3`): `h` is Boolean as a conjunct, `g` meets it
-- inside the test and in the `ELSE` branch, and `a2` meets `a3` only through `a2 = a3`.
private def nested : ModuleUnit :=
  param "nested" wideParameters (.ifThenElse (bin "=" (ref "g") (bin "/\\" (ref "h") (bin "<" (ref "a1") (nat 0))))
    (bin "/\\" (bin "=" (ref "a2") (ref "a3")) (bin "<" (bin "+" (ref "a3") (nat 1)) (nat 0)))
    (bin "=" (ref "h") (ref "g")))
example : (check [nested, defn "P" (call "nested" (zeros 8 ++ [ref "TRUE", ref "FALSE"]))]).toOption.isSome := by
  decide
example : diagnostic (check [nested, defn "P" (call "nested" (zeros 8 ++ [nat 0, ref "FALSE"]))]) =
    some (.inDefinition "P" (.inDefinition "nested" (.typeMismatch .int .bool))) := by decide
-- A conflicting candidate (`SortInference.Examples.conflicting`): `a1` meets the integer
-- `h` in the test and is Boolean as the `ELSE` branch. No sorting exists; the all-`Int`
-- error is reported.
example : diagnostic (check [param "bad" wideParameters
      (.ifThenElse (bin "=" (ref "a1") (ref "h")) (bin "<" (ref "h") (nat 0)) (ref "a1"))]) =
    some (.inDefinition "bad" (.typeMismatch .bool .int)) := by decide

-- Mismatch controls. At the call: a wrong-sort actual, and a wrong arity.
example : diagnostic (check [wide, defn "P" (wideCall (zeros 8) (ref "TRUE") (nat 0))]) =
    some (.inDefinition "P" (.inDefinition "wide" (.typeMismatch .bool .int))) := by decide
example : diagnostic (check [wide, defn "P" (wideCall (zeros 8) (nat 0) (nat 0))]) =
    some (.inDefinition "P" (.inDefinition "wide" (.typeMismatch .bool .int))) := by decide
example : diagnostic (check [wide, defn "P" (call "wide" (zeros 9))]) =
    some (.inDefinition "P" (.arityMismatch "wide" 10 9)) := by decide
-- At the declaration: a parameter used as both sorts, directly and through `=`. The
-- all-`Int` error is reported, as for at most `maxParameters` parameters.
example : diagnostic (check [param "bad" wideParameters
      (bin "/\\" (bin "=" (bin "+" (ref "a1") (nat 1)) (nat 2)) (ref "a1"))]) =
    some (.inDefinition "bad" (.typeMismatch .bool .int)) := by decide
example : diagnostic (check [param "bad" wideParameters
      (.junction .conjunction [bin "=" (ref "g") (ref "a1"), ref "g", bin "<" (ref "a1") (nat 1)])]) =
    some (.inDefinition "bad" (.typeMismatch .bool .int)) := by decide
-- A body that is not well formed for any sorting is still rejected.
example : diagnostic (check [param "bad" wideParameters
      (bin "/\\" (ref "g") (bin "=" (ref "x") (ref "TRUE")))]) =
    some (.inDefinition "bad" (.typeMismatch .int .bool)) := by decide
-- Parameter checks are unchanged; above `maxParameters` they keep the old diagnostic.
example : diagnostic (check [param "wide2" (wideParameters.set 9 "g") (ref "g")]) =
    some (.unsupportedDeclaration "definition with more than 8 parameters") := by decide
example : diagnostic (check [.definition (.operator .ordinary
      (.ident "wide2" ((wideParameters.map (.ident · 0)).set 9 (.ident "F" 1))) (ref "TRUE"))]) =
    some (.unsupportedDeclaration "definition with more than 8 parameters") := by decide
-- Outside the fragment (here, `CHOOSE`) the bound stays.
example : diagnostic (check [param "wide2" wideParameters
      (.choose (.ident "z") none (bin "=" (ref "z") (ref "a1")))]) =
    some (.unsupportedDeclaration "definition with more than 8 parameters") := by decide

end FirstOrder

namespace Rejections

private def check (units : List ModuleUnit) (signature : Signature := []) (extendsModules : List Ident := []) :=
  elaborate exports signature ⟨"Rejections", extendsModules, units⟩

example : diagnostic (check [] [] ["Unresolved"]) = some (.unresolvedImport "Unresolved") := by decide
example : diagnostic (elaborate [] [] ⟨"M", ["Apalache"], []⟩) =
    some (.unresolvedImport "Apalache") := by decide
example : diagnostic (check [] [] ["Integers", "Integers"]) = some (.duplicateImport "Integers") := by decide
example : diagnostic (check [.variables ["x"]]) = some (.missingSort "x") := by decide
example : diagnostic (check [] [("x", .bool)]) = some (.unexpectedSort "x") := by decide
example : diagnostic (check [.variables ["x"]] [("x", .int), ("x", .bool)]) =
    some (.duplicateSort "x") := by decide
example : diagnostic (check [defn "P" (ref "TRUE"), defn "P" (ref "FALSE")]) =
    some (.conflictingName "P") := by decide
example : diagnostic (check [defn "Len" (nat 0)] [] ["Sequences"]) = some (.conflictingName "Len") := by decide
example : diagnostic (check [defn "P" (ref "Later"), defn "Later" (ref "TRUE")]) =
    some (.inDefinition "P" (.unknownName "Later")) := by decide
example : diagnostic (check [defn "P" (.ref (.operator (.ident "TRUE")) [.expr (nat 0)] [])]) =
    some (.inDefinition "P" (.arityMismatch "TRUE" 0 1)) := by decide
example : diagnostic (check [defn "P" (bin "=" (nat 0) (ref "FALSE"))]) =
    some (.inDefinition "P" (.typeMismatch .int .bool)) := by decide
example : diagnostic (check [defn "P" (bin ":=" (prime (ref "TRUE")) (ref "FALSE"))]) =
    some (.inDefinition "P" (.requiresImport ":=" .apalache)) := by decide
example : diagnostic (check [defn "P" (bin "::=" (prime (ref "TRUE")) (ref "FALSE"))] [] ["Apalache"]) =
    some (.inDefinition "P" (.unsupportedOperator "::=")) := by decide
example : diagnostic (check [defn "P" (bin "+" (nat 0) (nat 1))] [] ["Apalache"]) =
    some (.inDefinition "P" (.requiresImport "+" .integers)) := by decide
example : diagnostic (check [defn "P" (prime (ref "TRUE")), defn "Q" (prime (ref "P"))]) =
    some (.inDefinition "Q" .primeOfAction) := by decide
example : diagnostic (check [defn "P" (prime (ref "TRUE"))] >>= (·.statePredicate "P")) =
    some (.actionInState "P") := by decide
example : diagnostic (check [defn "P" (nat 0)] >>= (·.stepPredicate "P")) =
    some (.typeMismatch .bool .int) := by decide
example : diagnostic (check [defn "P" (.rigidQuant .exists
      (.bounded [⟨.names ["TRUE"], .setEnum [ref "FALSE"]⟩]) (ref "TRUE"))]) =
    some (.inDefinition "P" (.conflictingName "TRUE")) := by decide
example : diagnostic (check [defn "P" (.rigidQuant .exists
      (.bounded [⟨.names ["v"], .setEnum [ref "FALSE", nat 0]⟩]) (ref "v"))]) =
    some (.inDefinition "P" (.typeMismatch .bool .int)) := by decide
example : diagnostic (check [defn "P" (.action .square (ref "TRUE") (nat 0))]) =
    some (.inDefinition "P" (.unsupportedExpression "action bracket")) := by decide
example : diagnostic (check [defn "P" (.fairness .weak (prime (nat 0)) (ref "TRUE"))]) =
    some (.inDefinition "P" .actionInObservation) := by decide
example : diagnostic (check [defn "P" (bin ":=" (nat 1) .oldValue)] [] ["Apalache"]) =
    some (.inDefinition "P" (.unsupportedExpression "EXCEPT or @")) := by decide
example : diagnostic (check [defn "Init" (ref "TRUE"), .assumption none (ref "FALSE")]) =
    some (.unsupportedDeclaration "ASSUME") := by decide
example : diagnostic (check [.definition (.operator .ordinary (.infix "a" (.symbol "++") "b") (ref "a"))]) =
    some (.unsupportedDeclaration "definition other than an identifier operator") := by decide
example : diagnostic (check [.definition (.operator .ordinary (.ident "P" [.ident "F" 1]) (ref "TRUE"))]) =
    some (.unsupportedDeclaration "definition with an operator parameter") := by decide

-- Apalache's operator admits ordinary scalar equality even without a primed left-hand side.
example : ((check [defn "P" (bin ":=" (nat 0) (nat 1))] [] ["Apalache"] >>= (·.statePredicate "P")).map
    (fun p => p.check (Signature.noRigid []) (intState [] (fun _ => 0)))).toOption = some false := by decide

end Rejections

end Silmaril.Logic.Temporal.TLA.Elaborator.Examples
