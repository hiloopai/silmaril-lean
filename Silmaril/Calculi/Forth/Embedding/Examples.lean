module

meta import Silmaril.Calculi.Forth.Embedding.Defs
meta import Silmaril.Calculi.Forth.Reference.Defs

/-! # Executions of compiled Forth on the shared Forsp machine -/

namespace Silmaril.Calculi.Forth

namespace Embedding

-- The target entry point also supports dictionaries that the text dialect
-- cannot express. The names of helper primitives are safe as user symbols.
private meta def mutualWords : Target String String StackOp :=
  Target.stack
    [("enter", [.branch "choose" "end"]), ("choose", [.call "enter"]),
     ("end", [.prim .dup]), ("end", [.prim .drop])]
    (· == "more")

#guard mutualWords.run 120 ⟨[.call "enter"], ["more", "more", "stop", "end"], []⟩ ==
  .done (mutualWords.store ["end", "end"])

#guard mutualWords.run 1 ⟨[.call "quote"], [], []⟩ ==
  .error (.unbound (.name "quote")) (mutualWords.store [])

#guard match mutualWords.run 4 ⟨[.branch "end" "end"], [], []⟩ with
  | .error .underflow _ => true
  | _ => false

private meta def check (src : String) (fuel : Nat)
    (expected : Target Int Nat Concrete.Prim → Result Int Nat Concrete.Prim → Bool) : Bool :=
  match Concrete.parse src with
  | .error _ => false
  | .ok p =>
    let t := compile p
    expected t (t.run fuel ⟨p.main, [], []⟩)

#guard check ": fact dup 0= if drop 1 else dup 1 - recurse * then ; 5 fact" 640
  (fun t r => r == .done (t.store [120]))

#guard check ": x 9 ; : y x ; : x 11 ; y x" 60 (fun t r => r == .done (t.store [11, 9]))

#guard check ": forever recurse ; forever" 120 (fun _ r => match r with
  | .more _ => true
  | _ => false)

#guard check "1 0 /" 6 (fun t r => r == .error (.primitive "invalid operand") (t.store [0, 1]))
#guard check "drop" 4 (fun t r => r == .error .underflow (t.store []))

end Embedding

namespace Reference

-- Quoting and fetching protect arbitrary data, including callable objects.
private meta def bomb : Forsp.Reference.Value := .closure (.list [.sym "absent"]) [] 93

#guard run 80 [.lit bomb, .lit (.sym "quote"), .prim .over, .prim .rot] [] {} ==
  .done ⟨env, [bomb, bomb, .sym "quote"], {}⟩

#guard match run 22 [.prim .rot] [.data 1, .data 2] {} with
  | .error .underflow _ => true
  | _ => false

end Reference
end Silmaril.Calculi.Forth
