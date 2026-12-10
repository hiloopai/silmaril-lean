module

public import Silmaril.Calculi.Forsp.Sharing.Text
import Silmaril.Calculi.Forsp.Sharing.Thms
meta import Silmaril.Calculi.Forsp.Sharing.Text

/-! # Observations compared with the pinned Forsp C interpreter -/

namespace Silmaril.Calculi.Forsp.Sharing.Checks

open Reference (Value)

/-- Each program prints the result of a Forsp identity test. -/
public def cases : List (String × Bool) :=
  [("(env env eq print)", true),
   ("(env car env car eq print)", true),
   ("(env cdr env cdr eq print)", true),
   ("(env 9 $x env cdr eq print)", true),
   ("(env car 9 $x env cdr car eq print)", true),
   ("(7 $x env car 7 $x env car eq print)", false),
   ("((7 $x env) $f f f eq print)", false),
   ("((7 $x env) $f f car f car eq print)", false),
   ("((7 $x env) $f f cdr f cdr eq print)", true),
   ("(env (env) $f 1 $x f eq print)", true),
   ("((7 $x) $f env f env eq print)", true),
   ("((7 $x env (env)) $maker maker $f f eq print)", true),
   ("(^env $saved (9) $env saved saved eq print)", true),
   ("(1 stack stack cdr eq print)", true),
   ("(1 stack $s stack ^s eq print)", true),
   ("(1 stack $s $x ^x stack ^s eq print)", false),
   ("(1 2 stack $s $b stack ^s cdr eq print)", true),
   ("(1 1 stack $s 't cswap stack ^s eq print)", false),
   ("(1 1 stack $s 't cswap stack cdr ^s cdr eq print)", false),
   ("(1 1 stack $s 'no cswap stack ^s eq print)", true),
   ("(9 1 1 stack $s 't cswap stack cdr cdr ^s cdr cdr eq print)", true),
   ("(1 stack $s 2 stack $q 3 stack cdr cdr ^s eq print)", true),
   ("(1 stack '(1) eq print)", false),
   ("(1 stack '() 1 cons eq print)", false),
   ("(1 stack read eq print) (1)", false),
   ("(1 stack $s (2 $x stack) $f f ^s eq print)", true),
   ("(^stack $saved 3 $stack 1 saved saved cdr eq print)", true),
   ("(stack '() eq print)", true),
   ("(env stack car env eq print)", true),
   ("((env) $f ^f stack car ^f eq print)", true),
   ("(env 1 2 cons $p env cdr eq print)", true)]

private def output (fuel : Nat) (text : String) : Option (List Value) :=
  match runFile fuel text with
  | .ok ⟨.done st, _⟩ => some st.world.output
  | _ => none

#guard (cases.filter fun (text, yes) =>
  output 200 text != some [if yes then Reference.truth else .nil]).isEmpty

-- Check all safe keys, in order, and the exact primitive value of each.
-- The C test omits the five ptr-* bindings via USE_LOWLEVEL=0.
public def safeKeys : List String :=
  [">>", "<<", "nand", "*", "-", "env", "stack", "print", "read", "tag", "cswap",
   "eq", "cdr", "car", "cons", "pop", "push"]

public def inspectEnv : String :=
  let check (name : String) (n : Nat) :=
    let binding := "env " ++ String.join (List.replicate n "cdr ") ++ "car "
    binding ++ "car print " ++ binding ++ "cdr ^" ++ name ++ " eq print "
  let checks := safeKeys.zipIdx.map fun (name, i) => check name i
  "(" ++ String.join checks ++ "env " ++ String.join (List.replicate safeKeys.length "cdr ") ++
    "'() eq print)"

#guard output 2000 inspectEnv ==
  some (safeKeys.flatMap (fun k => [.sym k, Reference.truth]) ++ [Reference.truth])

/-- Check every reflection along a completed trace. A fallback on
inconsistent metadata must not make a test pass accidentally. -/
private def tracked : Nat → Machine → Bool
  | _, ⟨.done _, _⟩ => true
  | n + 1, ⟨.more c, r⟩ =>
    let valid := match c.ctrl with
      | .force (.prim .stack) _ => (image r .stack c.store).isSome
      | .force (.prim .env) _ => (image r .env c.store).isSome
      | _ => true
    valid && tracked n (step c r)
  | _, _ => false

public def checkedTrace (fuel : Nat) (text : String) : Bool :=
  match runFile 0 text with
  | .ok m => tracked fuel m
  | .error _ => false

#guard cases.all (fun (text, _) => checkedTrace 200 text) && checkedTrace 2000 inspectEnv

-- Suspension just after the first env query must retain the allocation history.
#guard match runFile 2 "(env env eq print)" with
  | .ok m => match (drive 7 m).result with
    | .done st => st.world.output == [Reference.truth]
    | _ => false
  | _ => false

#guard match runFile 30 "(env $x car)" with
  | .ok ⟨.error .underflow st, _⟩ => st.stack.isEmpty
  | _ => false

-- These names can be shadowed without making the program reflective.
#guard match runFile 50 "(3 $env 4 $stack env stack -)" with
  | .ok ⟨.done st, _⟩ => st.stack == [.data (-1)]
  | _ => false

-- Existing text evaluation deliberately retains its fresh-snapshot behavior.
#guard match ForspSyntax.runFile 9 "(env env eq print)" with
  | .ok (.done st) => st.world.output == [.nil]
  | _ => false

end Silmaril.Calculi.Forsp.Sharing.Checks
