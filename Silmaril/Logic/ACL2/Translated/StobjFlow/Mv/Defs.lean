module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Defs

@[expose] public section

/-!
Multiple-value returns with stobjs, in ACL2's logical representation.

ACL2 translates `(mv x1 ... xn)` to the proper list `(cons x1 (cons ... (cons xn 'nil)))`, and
records the function's output signature in `stobjs-out`, one entry per value. `flowMv outs c`
checks that every way the term returns, through IF branches and closed lambdas, ends in such a
list whose positions match `outs`:

* a stobj position is that stobj's variable itself, as ACL2's translator requires for `mv`;
* an ordinary position is an ordinary value;
* the list has exactly `outs.length` elements.

`ValidMv` requires at least two values and no stobj twice. Variables and calls returning multiple
values (for example `mv-let` of a callee's result) are not supported, and are rejected.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

variable {S : Signature}

/-- At least two values, and no stobj returned twice. -/
def ValidMv (outs : List (Option Name)) : Bool := decide (2 ≤ outs.length) && decide (outs.reduceOption.Nodup)

/-- One returned value has the expected kind. A stobj value must be that stobj's variable. -/
def element (stobjs : List Name) (T : FlowTable S) {scope : List Name} {raw : Raw}
    (expected : Option Name) (c : Checked S scope raw) : Bool :=
  match expected with
  | some s => isVar c s && decide (flow stobjs T c = some (some s))
  | none => decide (flow stobjs T c = some none)

mutual
  /-- A proper CONS list whose elements have the expected kinds. -/
  def flowList (stobjs : List Name) (T : FlowTable S) {scope : List Name} :
      List (Option Name) → {raw : Raw} → Checked S scope raw → Bool
    | outs, _, .quote value _ => outs.isEmpty && decide (value = Object.nil)
    | outs, _, .call (.primitive .cons _ _) args => flowCons stobjs T outs args
    | _, _, .call (.primitive .equal _ _) _ => false
    | _, _, .call (.primitive .binaryAdd _ _) _ => false
    | _, _, .var _ _ => false
    | _, _, .ite _ _ _ => false
    | _, _, .call (.external _) _ => false
    | _, _, .lambda _ _ _ _ => false

  def flowCons (stobjs : List Name) (T : FlowTable S) {scope : List Name} :
      List (Option Name) → {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | [], _, _ => false
    | _ :: _, _, .nil => false
    | _ :: _, _, .cons _ .nil => false
    | expected :: rest, _, .cons head (.cons tail .nil) =>
        element stobjs T expected head && flowList stobjs T rest tail
    | _ :: _, _, .cons _ (.cons _ (.cons _ _)) => false
end

/-- Every return of the term is a multiple value matching `outs`. -/
def flowMv (stobjs : List Name) (T : FlowTable S) (outs : List (Option Name)) {scope : List Name} :
    {raw : Raw} → Checked S scope raw → Bool
  | _, .ite test yes no =>
      decide (flow stobjs T test = some none) && flowMv stobjs T outs yes && flowMv stobjs T outs no
  | _, .lambda (formals := formals) _ arity body args =>
      bindArgs stobjs T args (fun i => varKind stobjs (formals.get (i.cast arity.symm))) &&
        flowMv stobjs T outs body
  | _, c@(.quote _ _) => flowList stobjs T outs c
  | _, c@(.call _ _) => flowList stobjs T outs c
  | _, .var _ _ => false

/-- A value matching a multiple-value signature: a proper list with one element per entry, and a
recognized stobj in each stobj position. -/
def MvResult (recognizer : Name → Object → Bool) : List (Option Name) → Object → Prop
  | [], value => value = Object.nil
  | expected :: rest, value => ∃ head tail, value = .cons head tail ∧
      (∀ s, expected = some s → recognizer s head = true) ∧ MvResult recognizer rest tail

end Silmaril.Logic.ACL2.Translated.StobjFlow
