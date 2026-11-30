module

public import Silmaril.Calculi.BusyBeaver.BinaryLambda.Semantics.Defs
public import Mathlib.Computability.RE

/-!
# Full β-normal-form halting on binary lambda words

The observable input is `List Bool` with Mathlib's standard `Primcodable` instance.
A word must decode exactly and be closed. Normalization is reachability of a
full β-normal form in CSLib, including reduction under abstractions.
-/

@[expose] public section

namespace Silmaril.Calculi.BusyBeaver.BinaryLambda

open Cslib.LambdaCalculus.LocallyNameless

/-- Exactly decoded closed words that reach a full β-normal form. -/
def WordHalts (word : List Bool) : Prop :=
  ∃ term normal, decode word = some term ∧ Closed term ∧
    Relation.ReflTransGen Untyped.Term.FullBeta (toCSLib term) normal ∧
    normal.BetaNormal

private abbrev LTerm := Untyped.Term Nat
private abbrev Code := Nat.Partrec.Code

-- Use Mathlib's tree codes to encode certificate terms. The tags are used
-- solely as constructors here. Their partial-recursive evaluator is irrelevant.
private def pack : LTerm → Code
  | .bvar i => .comp (Denumerable.ofNat Code i) .zero
  | .fvar x => .prec (Denumerable.ofNat Code x) .zero
  | .abs body => .rfind' (pack body)
  | .app fn arg => .pair (pack fn) (pack arg)

private def unpack (code : Code) : LTerm :=
  code.recOn (.bvar 0) (.bvar 0) (.bvar 0) (.bvar 0)
    (fun _ _ fn arg => .app fn arg)
    (fun i _ _ _ => .bvar (Encodable.encode i))
    (fun x _ _ _ => .fvar (Encodable.encode x))
    (fun _ body => .abs body)

private theorem unpack_pack (term : LTerm) : unpack (pack term) = term := by
  induction term <;> simp_all [pack, unpack, Denumerable.encode_ofNat]

@[instance_reducible] private def termEncoding : Encodable LTerm := .ofLeftInverse pack unpack unpack_pack

-- This serializer is defined on certificate terms, which may have free
-- variables in subderivations. A starting term must have a BLC serialization.
private def serialize : LTerm → Option (List Bool)
  | .bvar i => some (List.replicate (i + 1) true ++ [false])
  | .fvar _ => none
  | .abs body => (serialize body).map (false :: false :: ·)
  | .app fn arg => do
    let left ← serialize fn
    let right ← serialize arg
    return false :: true :: (left ++ right)

private def freeNames : LTerm → List Nat
  | .bvar _ => []
  | .fvar x => [x]
  | .abs body => freeNames body
  | .app fn arg => freeNames fn ++ freeNames arg

-- An abstraction edge carries the fresh name used to open both bodies.
-- Boolean edges select the operator (false) or the operand (true).
private abbrev Direction := Bool ⊕ Nat
private abbrev Path := List Direction
private abbrev Trace := List (Path × LTerm)
private abbrev Certificate := LTerm × Trace

private def descend (terms : LTerm × LTerm) (edge : Direction) :
    Option (LTerm × LTerm) :=
  match edge, terms with
  | .inl false, (.app fn arg, .app fn' arg') =>
    if arg = arg' ∧ arg.LcAt 0 then some (fn, fn') else none
  | .inl true, (.app fn arg, .app fn' arg') =>
    if fn = fn' ∧ fn.LcAt 0 then some (arg, arg') else none
  | .inr x, (.abs body, .abs body') =>
    if x ∈ freeNames body ++ freeNames body' then none
    else some (body.open' (.fvar x), body'.open' (.fvar x))
  | _, _ => none

private def root (terms : LTerm × LTerm) : Bool :=
  match terms with
  | (.app (.abs body) arg, target) =>
    (Untyped.Term.abs body).LcAt 0 && arg.LcAt 0 && decide (body.open' arg = target)
  | _ => false

private def pathStep (state : Option (LTerm × LTerm)) (edge : Direction) :
    Option (LTerm × LTerm) :=
  state.bind (descend · edge)

private def checkStep (source target : LTerm) (path : Path) : Bool :=
  (path.foldl pathStep (some (source, target))).any root

private def traceStep (state : Option LTerm) (entry : Path × LTerm) : Option LTerm :=
  state.bind fun source => if checkStep source entry.2 entry.1 then some entry.2 else none

private def traceEnd (start : LTerm) (trace : Trace) : Option LTerm :=
  trace.foldl traceStep (some start)

private def verify (word : List Bool) (cert : Certificate) : Bool :=
  let (start, trace) := cert
  decide (serialize start = some word) && start.LcAt 0 &&
    (traceEnd start trace).any fun term => decide (term.countRedexes = 0)

/-- Check one natural-number certificate for closed-word full β-normalization.
The certificate carries a starting term and a finite sequence of target
terms with redex paths. An empty trace is accepted for a closed normal form. -/
@[no_expose] def checkCertificate (word : List Bool) (index : Nat) : Bool :=
  letI := termEncoding
  (Encodable.decode (α := Certificate) index).any (verify word)

end Silmaril.Calculi.BusyBeaver.BinaryLambda
