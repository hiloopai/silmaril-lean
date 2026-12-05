module

public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

/-!
A restricted single-threaded stobj flow check for checked translated terms, connected to guarded
execution.

A `FlowTable` supplies each declared function's stobj signature: for every argument either the
stobj it must receive or `none`, and the stobj it returns or `none`. Primitives take and return
ordinary values. `flow` returns the kind of a term, `some s` for stobj `s` and `none` for an
ordinary value, and rejects a term with `none` (no kind) when:

* a stobj argument of a call is anything but the stobj variable itself;
* an ordinary argument, IF test, or a lambda actual bound to a non-stobj formal is a stobj;
* a lambda formal named by a stobj is bound to anything but that stobj;
* the two IF branches have different kinds.

These are the cases ACL2's translator rejects in the exported samples. Multiple values, stobj
arrays of child stobjs, and abstract stobjs are not covered.

Total evaluation, `Books` admission and guarded execution are unchanged; the theorem
`StobjFlow.guarded_recognized` connects them.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

/-- The stobj signatures of the declared functions. -/
structure FlowTable (S : Signature) where
  inputs : ∀ {n}, S.Symbol n → Fin n → Option Name
  output : ∀ {n}, S.Symbol n → Option Name

variable {S : Signature}

/-- The kind a variable has in a scope: its stobj if it names one. -/
def varKind (stobjs : List Name) (name : Name) : Option Name :=
  if name ∈ stobjs then some name else none

/-- The term is the variable `name`. -/
def isVar {scope : List Name} : {raw : Raw} → Checked S scope raw → Name → Bool
  | _, .var slot _, name => decide (scope.get slot = name)
  | _, .quote _ _, _ => false
  | _, .ite _ _ _, _ => false
  | _, .call _ _, _ => false
  | _, .lambda _ _ _ _, _ => false

mutual
  /-- The stobj kind of a term, or `none` when the flow is rejected. -/
  def flow (stobjs : List Name) (T : FlowTable S) {scope : List Name} :
      {raw : Raw} → Checked S scope raw → Option (Option Name)
    | _, .var slot _ => some (varKind stobjs (scope.get slot))
    | _, .quote _ _ => some none
    | _, .ite test yes no => do
        let testKind ← flow stobjs T test
        let kind ← flow stobjs T yes
        let other ← flow stobjs T no
        if testKind = none ∧ other = kind then some kind else none
    | _, .call (.primitive _ _ _) args =>
        if flowArgs stobjs T args (fun _ => none) then some none else none
    | _, .call (.external declared) args =>
        if flowArgs stobjs T args (T.inputs ⟨_, declared⟩) then some (T.output ⟨_, declared⟩) else none
    | _, .lambda (formals := formals) _ arity body args =>
        if bindArgs stobjs T args (fun i => varKind stobjs (formals.get (i.cast arity.symm))) then
          flow stobjs T body
        else none

  /-- Call actuals: a stobj position needs that stobj's variable; other positions an ordinary value. -/
  def flowArgs (stobjs : List Name) (T : FlowTable S) {scope : List Name} :
      {raw : RawArgs} → CheckedArgs S scope raw → (Fin raw.arity → Option Name) → Bool
    | _, .nil, _ => true
    | _, .cons head tail, expected =>
        (match expected (Fin.mk 0 (Nat.succ_pos _)) with
          | some s => isVar head s && decide (flow stobjs T head = some (some s))
          | none => decide (flow stobjs T head = some none)) &&
        flowArgs stobjs T tail fun i => expected (Fin.succ i)

  /-- Lambda actuals: each has exactly the kind its formal expects. -/
  def bindArgs (stobjs : List Name) (T : FlowTable S) {scope : List Name} :
      {raw : RawArgs} → CheckedArgs S scope raw → (Fin raw.arity → Option Name) → Bool
    | _, .nil, _ => true
    | _, .cons head tail, expected =>
        decide (flow stobjs T head = some (expected (Fin.mk 0 (Nat.succ_pos _)))) && bindArgs stobjs T tail fun i => expected (Fin.succ i)
end

/-- Every stobj variable in scope holds a recognized stobj. -/
def Recognized (stobjs : List Name) (recognizer : Name → Object → Bool) {scope : List Name}
    (env : Fin scope.length → Object) : Prop :=
  ∀ i, scope.get i ∈ stobjs → recognizer (scope.get i) (env i) = true

/-- The model law the flow check relies on: a declared function returning stobj `s`, called with
its guard satisfied and recognized stobj arguments, returns a recognized `s`. -/
def TableLaw (M : Interpretation S) (G : GuardTable S) (T : FlowTable S)
    (recognizer : Name → Object → Bool) : Prop :=
  ∀ {n} (f : S.Symbol n) (args : Fin n → Object) (s : Name), T.output f = some s →
    G.external f args = true → (∀ i t, T.inputs f i = some t → recognizer t (args i) = true) →
    recognizer s (M f args) = true

end Silmaril.Logic.ACL2.Translated.StobjFlow
