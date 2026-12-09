module

public import Silmaril.Logic.ACL2.Translated.StobjFlow.Mv.Defs
public import Silmaril.Logic.ACL2.Standard.Pure.Defs

@[expose] public section

/-!
A caller that binds the multiple values of a declared function with `mv-let`.

ACL2 8.7 translates a closed `(mv-let (x0 ... xk) (f a1 ... am) body)` to

```
((lambda (mv) ((lambda (x0 ... xk) body) (mv-nth '0 mv) ... (mv-nth 'k mv))) (f a1 ... am))
```

`mvLet` recognizes exactly this shape and checks:

* the callee `f` has a declared multiple-value signature `outs` in an `MvTable` (`ValidMv`), and
  its actuals pass the existing `flowArgs` check against `f`'s stobj inputs;
* the actuals of the inner lambda are `(mv-nth 'j mv)` for `j = 0, 1, ...`, in order, one per
  binder;
* state-position binding (`bindsOuts`): a stobj position of `outs` binds that stobj's own name,
  and an ordinary position does not bind a stobj name;
* the body passes the existing single-value `flow` check, and returns every stobj bound by the
  `mv-let` (`returnsBound`);
* multiple-value functions are called only in the bound position (`singleValued`).

`flowCaller` accepts either such an `mv-let` or a single-value body with no multiple-value call.
Free variables passed through the `mv-let` lambdas, nested `mv-let`s and `mv-let`s below other
forms are not supported, and are rejected.

The soundness proof needs two model laws besides `TableLaw`. `MvTableLaw` says a declared
multiple-value function, called within its guard on recognized stobjs, returns a value matching
its declared signature (`MvResult`). `NthLaw` says the symbol checked as `mv-nth` is interpreted as
ACL2's logical `Object.mvNth`.
-/

namespace Silmaril.Logic.ACL2.Translated.StobjFlow

open Standard Guards

variable {S : Signature}

/-- Declared multiple-value output signatures (`stobjs-out`) of the multiple-value functions;
`none` for single-valued functions. -/
abbrev MvTable (S : Signature) := ∀ {n}, S.Symbol n → Option (List (Option Name))

mutual
  /-- No multiple-value function is called anywhere in the term. -/
  def singleValued (MT : MvTable S) {scope : List Name} : {raw : Raw} → Checked S scope raw → Bool
    | _, .var _ _ => true
    | _, .quote _ _ => true
    | _, .ite test yes no => singleValued MT test && singleValued MT yes && singleValued MT no
    | _, .call (.primitive _ _ _) args => singleValuedArgs MT args
    | _, .call (.external declared) args => (MT ⟨_, declared⟩).isNone && singleValuedArgs MT args
    | _, .lambda _ _ body args => singleValued MT body && singleValuedArgs MT args

  def singleValuedArgs (MT : MvTable S) {scope : List Name} :
      {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => true
    | _, .cons head tail => singleValued MT head && singleValuedArgs MT tail
end

/-- The quoted value of a term, if it is a quotation. -/
def quoted? {scope : List Name} : {raw : Raw} → Checked S scope raw → Option Object
  | _, .quote value _ => some value
  | _, .var _ _ => none
  | _, .ite _ _ _ => none
  | _, .call _ _ => none
  | _, .lambda _ _ _ _ => none

/-- The term is a variable. -/
def isLocal {scope : List Name} : {raw : Raw} → Checked S scope raw → Bool
  | _, .var _ _ => true
  | _, .quote _ _ => false
  | _, .ite _ _ _ => false
  | _, .call _ _ => false
  | _, .lambda _ _ _ _ => false

/-- Exactly one actual, a variable. -/
def lastLocal {scope : List Name} : {raw : RawArgs} → CheckedArgs S scope raw → Bool
  | _, .nil => false
  | _, .cons head .nil => isLocal head
  | _, .cons _ (.cons _ _) => false

/-- The actuals `'j v` of `(mv-nth 'j v)`, with `v` a variable. -/
def projectionArgs (j : Nat) {scope : List Name} : {raw : RawArgs} → CheckedArgs S scope raw → Bool
  | _, .nil => false
  | _, .cons index rest => decide (quoted? index = some (Object.integer j)) && lastLocal rest

/-- `(mv-nth 'j v)`, with `mv-nth` the external function named `mvNth`. -/
def projection (mvNth : Name) (j : Nat) {scope : List Name} : {raw : Raw} → Checked S scope raw → Bool
  | _, .call (name := name) (.external _) args => decide (name = mvNth) && projectionArgs j args
  | _, .call (.primitive _ _ _) _ => false
  | _, .var _ _ => false
  | _, .quote _ _ => false
  | _, .ite _ _ _ => false
  | _, .lambda _ _ _ _ => false

/-- The actuals `(mv-nth 'j v) (mv-nth 'j+1 v) ...`, in order. -/
def projections (mvNth : Name) {scope : List Name} : Nat → {raw : RawArgs} → CheckedArgs S scope raw → Bool
  | _, _, .nil => true
  | j, _, .cons head tail => projection mvNth j head && projections mvNth (j + 1) tail

/-- State-position binding: one binder per value; a stobj position binds that stobj's own name, and
an ordinary position binds a name that is not a stobj. -/
def bindsOuts (stobjs : List Name) : List (Option Name) → List Name → Bool
  | [], [] => true
  | some s :: outs, binder :: binders => decide (binder = s) && bindsOuts stobjs outs binders
  | none :: outs, binder :: binders => decide (binder ∉ stobjs) && bindsOuts stobjs outs binders
  | _, _ => false

/-- Every stobj bound by the `mv-let` is the body's single returned stobj. -/
def returnsBound (outs : List (Option Name)) (kind : Option Name) : Bool :=
  outs.all fun expected => expected.isNone || decide (expected = kind)

/-- A call of a declared multiple-value function whose actuals flow; its declared signature. -/
def mvCall (stobjs : List Name) (T : FlowTable S) (MT : MvTable S) {scope : List Name} :
    {raw : Raw} → Checked S scope raw → Option (List (Option Name))
  | _, .call (.external declared) args =>
      match MT ⟨_, declared⟩ with
      | some outs =>
          if ValidMv outs && flowArgs stobjs T args (T.inputs ⟨_, declared⟩) && singleValuedArgs MT args then
            some outs
          else none
      | none => none
  | _, .call (.primitive _ _ _) _ => none
  | _, .var _ _ => none
  | _, .quote _ _ => none
  | _, .ite _ _ _ => none
  | _, .lambda _ _ _ _ => none

/-- The single actual of the outer `mv-let` lambda: a multiple-value call. -/
def mvCallArgs (stobjs : List Name) (T : FlowTable S) (MT : MvTable S) {scope : List Name} :
    {raw : RawArgs} → CheckedArgs S scope raw → Option (List (Option Name))
  | _, .nil => none
  | _, .cons call .nil => mvCall stobjs T MT call
  | _, .cons _ (.cons _ _) => none

/-- The inner `mv-let` lambda: binders checked against `outs`, actuals the projections, and the
body's single-value kind. -/
def mvBinding (stobjs : List Name) (T : FlowTable S) (MT : MvTable S) (mvNth : Name)
    (outs : List (Option Name)) {scope : List Name} : {raw : Raw} → Checked S scope raw → Option (Option Name)
  | _, .lambda (formals := binders) _ _ body args =>
      if bindsOuts stobjs outs binders && projections mvNth 0 args && singleValued MT body then
        match flow stobjs T body with
        | some kind => if returnsBound outs kind then some kind else none
        | none => none
      else none
  | _, .var _ _ => none
  | _, .quote _ _ => none
  | _, .ite _ _ _ => none
  | _, .call _ _ => none

/-- ACL2's translated `mv-let` of a multiple-value call; the kind of its single value. -/
def mvLet (stobjs : List Name) (T : FlowTable S) (MT : MvTable S) (mvNth : Name) {scope : List Name} :
    {raw : Raw} → Checked S scope raw → Option (Option Name)
  | _, .lambda _ _ inner args =>
      match mvCallArgs stobjs T MT args with
      | some outs => mvBinding stobjs T MT mvNth outs inner
      | none => none
  | _, .var _ _ => none
  | _, .quote _ _ => none
  | _, .ite _ _ _ => none
  | _, .call _ _ => none

/-- A caller body: an `mv-let` of a multiple-value call, or a single-value body with no
multiple-value call. -/
def flowCaller (stobjs : List Name) (T : FlowTable S) (MT : MvTable S) (mvNth : Name) {scope : List Name}
    {raw : Raw} (c : Checked S scope raw) : Option (Option Name) :=
  match mvLet stobjs T MT mvNth c with
  | some kind => some kind
  | none => if singleValued MT c then flow stobjs T c else none

/-- Model law for multiple-value functions: a declared one, called with its guard satisfied and
recognized stobj arguments, returns a value matching its declared signature. -/
def MvTableLaw (M : Interpretation S) (G : GuardTable S) (T : FlowTable S) (MT : MvTable S)
    (recognizer : Name → Object → Bool) : Prop :=
  ∀ {n} (f : S.Symbol n) (args : Fin n → Object) (outs : List (Option Name)), MT f = some outs →
    G.external f args = true → (∀ i t, T.inputs f i = some t → recognizer t (args i) = true) →
    MvResult recognizer outs (M f args)

/-- Model law for `mv-nth`: the external function named `mvNth` has arity two and is ACL2's
logical `mv-nth`. -/
def NthLaw (M : Interpretation S) (mvNth : Name) : Prop :=
  ∀ {n} (f : S.Symbol n) (args : Fin n → Object), f.val = mvNth →
    ∃ two : n = 2, M f args = (args (Fin.cast two.symm 0)).mvNth (args (Fin.cast two.symm 1))

end Silmaril.Logic.ACL2.Translated.StobjFlow
