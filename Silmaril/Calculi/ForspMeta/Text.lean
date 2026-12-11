module

public import Silmaril.Calculi.ForspSyntax.Eval

/-!
# A self-interpreter in reference Forsp

This independent demo uses only the standard handler. The operand stack
is shared. Guest names live in an association list and guest closures
are actual host thunks that re-enter the interpreter.
-/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta.Text

/-- Supply a guest program as the next reader object. No guest instruction
is spliced into this program. See the README for the observation boundary. -/
def source : String := r#"(
  ; condition (yes) (no) choose
  ($no $yes $test ^yes ^no ^test cswap $take $_ take) $choose

  ; Build a dictionary of first-class primitive values, newest first.
  ($install $names
    ^names '() eq ('())
      (^names cdr ^install install ^names car push ^names car cons cons) choose
  ) $install
  '(>> << nand * - env stack print read tag cswap eq cdr car cons pop push)
  ^install install $initial

  ($find $key $dict
    ^dict '() eq (unbound-guest-name)
      (^dict car $entry
       ^entry car ^key eq (^entry cdr) (^dict cdr ^key ^find find) choose) choose
  ) $find

  ; Fresh pairs for a guest env snapshot, with shared binding values.
  ($copy $dict
    ^dict '() eq ('())
      (^dict cdr ^copy copy ^dict car $entry ^entry cdr ^entry car cons cons) choose
  ) $copy

  ; Test binding identity, so aliases of push, pop and env also work.
  ; All other primitives see just the guest operands on the host stack.
  ($dict $bound
    ^bound ^pop eq
      ($key $value ^key tag 1 eq
        (^dict ^value ^key cons cons) (invalid-guest-key) choose)
      (^bound ^push eq
        ($key ^dict ^key ^find find ^dict)
        (^bound ^env eq (^dict ^copy copy ^dict) (bound ^dict) choose) choose)
    choose
  ) $apply

  ; code dict self -> updated dict, above the guest operands
  ($walk $dict $code
    ^code '() eq (^dict)
      (^code car $cmd ^code cdr $rest
       ^cmd 'quote eq
         (^rest car ^rest cdr ^dict ^walk walk)
         (^cmd tag $kind
          ^kind 1 eq
            (^dict ^cmd ^find find ^dict apply)
            (^kind 3 eq ('t) (^kind 0 eq) choose
             ; Capture this body and dictionary. Discard local bindings on return.
             ((^cmd ^dict ^walk walk $local)) (^cmd) choose
             ^dict) choose
          $next ^rest ^next ^walk walk)
       choose)
    choose
  ) $walk

  read ^initial ^walk walk $final
)"#

/-- Use the ordinary file interface. Further objects are available to guest `read`. -/
def run (hostFuel : Nat) (guest : String) : Except ForspSyntax.ReadError ForspSyntax.FileResult :=
  ForspSyntax.runFile hostFuel (source ++ "\n" ++ guest)

end Silmaril.Calculi.ForspMeta.Text
