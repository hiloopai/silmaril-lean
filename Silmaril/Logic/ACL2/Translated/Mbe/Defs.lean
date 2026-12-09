module

public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

/-!
Guarded execution of `mbe` in checked translated terms.

ACL2 translates `(mbe :logic L :exec E)` to `(return-last 'mbe1-raw E L)`. The logical definition
of RETURN-LAST returns its last argument, so total evaluation (`Checked.eval`, under
`ReturnLastLaw`) yields the `:logic` value, and `Books` admission is unchanged.

`execute` runs only the `:exec` argument of such a call, as ACL2 execution does. Its guard
obligations (`execObligation`) follow the `:exec` code and never the `:logic` code. The equality
between the two branches is a separate Boolean condition (`mbeEquality`), checked at each `mbe`
reached by execution. Neither condition assumes the branches are equal. Every other call
evaluates all of its actuals, as in `Guards.guarded`.
-/

namespace Silmaril.Logic.ACL2.Translated.Mbe

open Standard Guards

def returnLastName : Name := ⟨"ACL2", "RETURN-LAST"⟩

def mbeName : Name := ⟨"ACL2", "MBE1-RAW"⟩

variable {S : Signature}

/-- The interpretation follows ACL2's logical definition `(return-last fn eager-arg last-arg) =
last-arg` wherever RETURN-LAST is declared with arity three. -/
def ReturnLastLaw (M : Interpretation S) : Prop :=
  ∀ (declared : S.arity returnLastName = some 3) (args : Fin 3 → Object), M ⟨_, declared⟩ args = args 2

/-- The actuals of an `mbe` call: the quoted tag MBE1-RAW, then the `:exec` and `:logic` code. -/
def mbeActuals : RawArgs → Bool
  | .cons (.quote (.symbol tag)) (.cons _ (.cons _ .nil)) => decide (tag = mbeName)
  | _ => false

/-- An `mbe` call site: RETURN-LAST applied to `mbeActuals`. -/
def IsMbe (name : Name) (actuals : RawArgs) : Bool := decide (name = returnLastName) && mbeActuals actuals

mutual
  /-- Execution: only the selected IF branch, only the `:exec` code of an `mbe`. -/
  def execute (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : Raw} → Checked S scope raw → Option Object
    | _, .var slot _ => some (env slot)
    | _, .quote value _ => some value
    | _, .ite test yes no => do
        if (← execute M G env test) = Object.nil then execute M G env no else execute M G env yes
    | _, .call (name := name) (actuals := actuals) callee args =>
        if IsMbe name actuals then executeMbe M G env args
        else do
          let values ← executeArgs M G env args
          if guardOf G callee values then some (callee.eval M values) else none
    | _, .lambda _ arity body args => do
        let values ← executeArgs M G env args
        execute M G (fun i => values (i.cast arity)) body

  def executeArgs (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw →
      Option (Fin raw.arity → Object)
    | _, .nil => some Fin.elim0
    | _, .cons head tail => do
        return Fin.cases (← execute M G env head) (← executeArgs M G env tail)

  /-- The `:exec` actual of an `mbe` call, the second of three. -/
  def executeMbe (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Option Object
    | _, .nil => none
    | _, .cons _ .nil => none
    | _, .cons _ (.cons exec _) => execute M G env exec
end

mutual
  /-- Guard obligations along the executed code, conditional at IF branches. -/
  def execObligation (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : Raw} → Checked S scope raw → Bool
    | _, .var _ _ => true
    | _, .quote _ _ => true
    | _, .ite test yes no =>
        execObligation M G env test &&
          if test.eval M env = Object.nil then execObligation M G env no else execObligation M G env yes
    | _, .call (name := name) (actuals := actuals) callee args =>
        if IsMbe name actuals then mbeExecObligation M G env args
        else execObligationArgs M G env args && guardOf G callee (args.eval M env)
    | _, .lambda _ arity body args =>
        execObligationArgs M G env args &&
          execObligation M G (fun i => args.eval M env (i.cast arity)) body

  def execObligationArgs (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => true
    | _, .cons head tail => execObligation M G env head && execObligationArgs M G env tail

  def mbeExecObligation (M : Interpretation S) (G : GuardTable S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => false
    | _, .cons _ .nil => false
    | _, .cons _ (.cons exec _) => execObligation M G env exec
end

mutual
  /-- At each `mbe` that execution reaches, the `:exec` and `:logic` values are equal. -/
  def mbeEquality (M : Interpretation S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : Raw} → Checked S scope raw → Bool
    | _, .var _ _ => true
    | _, .quote _ _ => true
    | _, .ite test yes no =>
        mbeEquality M env test &&
          if test.eval M env = Object.nil then mbeEquality M env no else mbeEquality M env yes
    | _, .call (name := name) (actuals := actuals) _ args =>
        if IsMbe name actuals then mbeNodeEquality M env args else mbeEqualityArgs M env args
    | _, .lambda _ arity body args =>
        mbeEqualityArgs M env args && mbeEquality M (fun i => args.eval M env (i.cast arity)) body

  def mbeEqualityArgs (M : Interpretation S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => true
    | _, .cons head tail => mbeEquality M env head && mbeEqualityArgs M env tail

  def mbeNodeEquality (M : Interpretation S) {scope : List Name}
      (env : Fin scope.length → Object) : {raw : RawArgs} → CheckedArgs S scope raw → Bool
    | _, .nil => false
    | _, .cons _ .nil => false
    | _, .cons _ (.cons _ .nil) => false
    | _, .cons _ (.cons exec (.cons logic .nil)) =>
        mbeEquality M env exec && decide (exec.eval M env = logic.eval M env)
    | _, .cons _ (.cons _ (.cons _ (.cons _ _))) => false
end

/-- Verified `mbe` guards: the guard's own obligations and equalities hold, and wherever the guard
is non-NIL, the body's obligations and its `mbe` equalities hold. The equalities are a separate
conjunct. -/
def Verified (M : Interpretation S) (G : GuardTable S) {formals : List Name} {guardRaw bodyRaw : Raw}
    (guard : Checked S formals guardRaw) (body : Checked S formals bodyRaw) : Prop :=
  ∀ env : Fin formals.length → Object,
    execObligation M G env guard = true ∧ mbeEquality M env guard = true ∧
      (guard.eval M env ≠ Object.nil →
        execObligation M G env body = true ∧ mbeEquality M env body = true)

end Silmaril.Logic.ACL2.Translated.Mbe
