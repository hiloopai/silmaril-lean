module

public import Silmaril.Logic.Temporal.TLA.Data.Tagged.Collections.Defs

/-! # Standard TLA+ finite sequences on tagged graphs -/

@[expose] public section

namespace Silmaril.Logic.Temporal.TLA.Data.Tagged

universe u

/-- The reference `UNION {[1..n -> S] : n \in Nat}`, with no length bound. -/
noncomputable def SetData.sequences (s : SetData.{u}) : SetData.{u} :=
  ⟨(ZFSet.range fun n : Nat => ((intRange 1 n).functionSet s).codes).sUnion⟩

/-- Recognize exactly graphs with domain `1..n` for some natural `n`.
The tuple map represents those graphs by their ordered outputs. -/
noncomputable def Value.asSequence (s : Value.{u}) : Option (List Value.{u}) :=
  decode Value.tuple s

inductive SequenceOp where
  | seq | len | append | head | tail
  deriving DecidableEq, Repr

def SequenceOp.arity : SequenceOp → Nat
  | .append => 2
  | _ => 1

/-- Fix one unspecified-value policy across valuations, preserving operand order. -/
abbrev SequencePolicy := SequenceOp → List Value.{u} → Value.{u}

noncomputable def Value.seq (invalid : SequencePolicy.{u}) (s : Value.{u}) : Value.{u} :=
  match s.asSet with
  | some set => .set set.sequences
  | none => invalid .seq [s]

noncomputable def Value.len (invalid : SequencePolicy.{u}) (s : Value.{u}) : Value.{u} :=
  match s.asSequence with
  | some xs => .integer xs.length
  | none => invalid .len [s]

noncomputable def Value.append (invalid : SequencePolicy.{u}) (s e : Value.{u}) : Value.{u} :=
  match s.asSequence with
  | some xs => .tuple (xs ++ [e])
  | none => invalid .append [s, e]

/-- The standard body is `s[1]`. Any recognized graph with that key supplies
the result. A missing key or non-function uses the fixed Head policy. -/
noncomputable def Value.head (invalid : SequencePolicy.{u}) (s : Value.{u}) : Value.{u} :=
  apply (fun _ _ => invalid .head [s]) s (.integer 1)

noncomputable def Value.tail (invalid : SequencePolicy.{u}) (s : Value.{u}) : Value.{u} :=
  match s.asSequence with
  | some (_ :: xs) => .tuple xs
  | _ => invalid .tail [s]

/-- The pinned `Len(s) == CHOOSE n \in Nat : DOMAIN s = 1..n`, with the
caller's choice and the fixed `DOMAIN` and interval policies. Unlike
`Value.len`, a non-sequence goes through the reference body. -/
noncomputable def Value.lenChoice (policy : Unspecified.{u}) (choice : Data.ChoicePolicy Value.{u})
    (s : Value.{u}) : Value.{u} :=
  choice.choose fun n => n.mem (.set SetData.naturals) ∧
    s.domain policy = interval policy (integer 1) n

/-- The pinned `s \o t` body at the integer lengths `a` and `b`:
`[i \in 1..(a + b) |-> IF i \leq a THEN s[i] ELSE t[i - a]]`. -/
noncomputable def Value.concatBody (policy : Unspecified.{u}) (s t : Value.{u}) (a b : Int) :
    Value.{u} := open Classical in
  .function (Graph.ofFn (SetData.intRange 1 (a + b)) fun i =>
    if (le policy i (integer a)).isTrue then apply policy s i
    else apply policy t (sub policy i (integer a)))

/-- The pinned `SubSeq(s, m, n) == [i \in 1..(1+n-m) |-> s[i+m-1]]` at integer
bounds. TLA+ gives `-` a higher precedence than `+`, so the bound is
`1 + (n - m)` and the index is `i + (m - 1)`. It is defined for every `s`: a
position outside `DOMAIN s`, or any position of a non-function, uses the
fixed application policy. -/
noncomputable def Value.subSeq (policy : Unspecified.{u}) (s : Value.{u}) (m n : Int) : Value.{u} :=
  .function (Graph.ofFn (SetData.intRange 1 (1 + (n - m))) fun i =>
    apply policy s (add policy i (sub policy (integer m) (integer 1))))

/-- The arm of the pinned `Tail(s) == CASE s # << >> -> [i \in 1..(Len(s)-1) |-> s[i+1]]`
at an integer length `n`. Like `Value.subSeq`, it is defined for every `s`. -/
noncomputable def Value.tailBody (policy : Unspecified.{u}) (s : Value.{u}) (n : Int) : Value.{u} :=
  .function (Graph.ofFn (SetData.intRange 1 (n - 1)) fun i => apply policy s (add policy i (integer 1)))

/-- The prefix recurrence in `Sequences.SelectSeq`: start with the empty
sequence and append the current element when the test holds. The fold visits
the entries at keys `1` through `Len(s)` in order. -/
def selectSeqPrefix {α : Type u} (keep : α → Bool) (xs : List α) : List α :=
  xs.foldl (fun acc x => if keep x then acc ++ [x] else acc) []

/-- The checked value interpretation is defined on sequence graphs whose
test returns a tagged Boolean at every entry. -/
noncomputable def Value.selectSeq (s : Value.{u}) (test : Value.{u} → Value.{u}) :
    Option Value.{u} := open Classical in
  match s.asSequence with
  | none => none
  | some xs =>
    if ∀ x ∈ xs, ∃ b : Bool, test x = boolean b then
      some (tuple (xs.filter fun x => decide (test x).isTrue))
    else none

end Silmaril.Logic.Temporal.TLA.Data.Tagged
