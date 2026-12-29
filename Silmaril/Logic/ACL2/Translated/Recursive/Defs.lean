module

public import Silmaril.Logic.ACL2.Recursive.Defs
public import Silmaril.Logic.ACL2.Translated.Defs
public import Silmaril.Logic.ACL2.Translated.Guards.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.Translated.Recursive

def conspName : Name := ⟨"COMMON-LISP", "CONSP"⟩
def cdrName : Name := ⟨"COMMON-LISP", "CDR"⟩
def carName : Name := ⟨"COMMON-LISP", "CAR"⟩
def eqName : Name := ⟨"COMMON-LISP", "EQ"⟩
def endpName : Name := ⟨"COMMON-LISP", "ENDP"⟩

/-- What a lowering may produce beyond the pure CDR-recursive profile. `old` is the signature of
the lowered old terms. With `integers`, a quoted integer is the core term `.int`. With `plus`, a
BINARY-+ call is an old term `.app plus`, and in a body a context around its two argument bodies.
A model of `old` gives `plus` its meaning; nothing here fixes it. -/
structure Profile where
  old : Signature
  integers : Bool
  plus : Option (old.Symbol 2)
  /-- With `calls`, a one- or two-argument call to an external symbol that `old` declares at that
  arity, and whose name is not reserved (`reservedNames`), is the old term `.app`. -/
  calls : Bool := false

/-- The pure CDR-recursive profile: no old symbols, no integers, no BINARY-+, no old calls. -/
def listProfile : Profile := ⟨Signature.empty, false, none, false⟩

variable {S : Signature} {scope : List Name} (P : Profile)

/-- Names the lowering gives a fixed meaning: the list functions it dispatches or relies on (CONSP,
CDR, CAR, EQ, ENDP) and the built-in primitives (CONS, EQUAL, BINARY-+). An old call never uses one,
at any arity. -/
def reservedNames : List Name :=
  [conspName, cdrName, carName, eqName, endpName, Primitive.cons.name, Primitive.equal.name,
    Primitive.binaryAdd.name]

/-- A call to a symbol of the old signature at the arity the old signature declares. Only external
callees with unreserved names qualify; built-in primitives and reserved names never do, whatever
arity a signature gives them. Unknown names and wrong arities give `none`. -/
def oldCallWith {name : Name} {k n : Nat} (callee : Callee S name k) (args : Fin k → Term P.old n) :
    Option (Term P.old n) :=
  match callee with
  | .external _ =>
      if P.calls ∧ name ∉ reservedNames then (P.old.resolve name k).map fun f => .app f args
      else none
  | .primitive .. => none

/-- Project the old terms of a profile. Cases are tried in order. A caller using EQ must establish
that its logical definition applies EQUAL to the same two arguments. -/
def oldTermWith : {raw : Raw} → Checked S scope raw → Option (Term P.old scope.length)
  | _, .var slot _ => some (.var slot)
  | _, .quote (literal := .symbol name) _ _ =>
      if name = Standard.Symbol.nil.toName then some .nil else none
  | _, .quote (literal := .integer value) _ _ => if P.integers then some (.int value) else none
  | _, .ite test yes no => do
      return .ite (← oldTermWith test) (← oldTermWith yes) (← oldTermWith no)
  | _, .call (.primitive .binaryAdd _ _) (.cons lhs (.cons rhs .nil)) =>
      match P.plus with
      | some plus => do
          let left ← oldTermWith lhs
          let right ← oldTermWith rhs
          return .app plus (Fin.cases left (Fin.cases right Fin.elim0))
      | none => none
  | _, .call (name := name) callee (.cons arg .nil) => do
      let t ← oldTermWith arg
      if name = conspName then some (.consp t)
      else if name = cdrName then some (.cdr t)
      else if name = carName then some (.car t)
      else oldCallWith P callee (Fin.cases t Fin.elim0)
  | _, .call (name := name) callee (.cons lhs (.cons rhs .nil)) => do
      if name = eqName ∨ name = Primitive.equal.name then
        return .equal (← oldTermWith lhs) (← oldTermWith rhs)
      else
        let left ← oldTermWith lhs
        let right ← oldTermWith rhs
        oldCallWith P callee (Fin.cases left (Fin.cases right Fin.elim0))
  | _, _ => none

def oldArgsWith : {args : RawArgs} → CheckedArgs S scope args →
    Option (Fin args.arity → Term P.old scope.length)
  | _, .nil => some Fin.elim0
  | _, .cons head tail => do
      return Fin.cases (← oldTermWith P head) (← oldArgsWith tail)

/-- Lower the checked term structurally. Calls to new symbols are separated from the
old terms in the tests and actuals. The member table resolves a call at its original arity.
A caller using ENDP must establish its logical complement law for CONSP. This lets the
CDR certificate check the actual recursive branch under a positive CONSP test. CONS, and BINARY-+
when the profile has `plus`, are contexts around their lowered argument bodies; this case comes
before the old-term fallback, so such a call is a context even when both arguments are old terms. -/
def lowerBodyWith (members : Signature) :
    {raw : Raw} → Checked S scope raw → Option (ACL2.Recursive.Body P.old members scope.length)
  | _, .ite (.call (name := name) callee (.cons arg .nil)) yes no => do
      if name = endpName then
        return .ite (.consp (← oldTermWith P arg)) (← lowerBodyWith members no)
          (← lowerBodyWith members yes)
      else
        return .ite (← oldTermWith P (.call callee (.cons arg .nil)))
          (← lowerBodyWith members yes) (← lowerBodyWith members no)
  | _, .ite test yes no => do
      return .ite (← oldTermWith P test) (← lowerBodyWith members yes) (← lowerBodyWith members no)
  | _, .call (.primitive .cons _ _) (.cons head (.cons tail .nil)) => do
      let left ← lowerBodyWith members head
      let right ← lowerBodyWith members tail
      return .apply (.cons (.var (0 : Fin 2)) (.var 1))
        (Fin.cases left (Fin.cases right Fin.elim0))
  | _, .call (.primitive .binaryAdd binary twoArgs) (.cons lhs (.cons rhs .nil)) =>
      match P.plus with
      | some plus => do
          let left ← lowerBodyWith members lhs
          let right ← lowerBodyWith members rhs
          return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
            (Fin.cases left (Fin.cases right Fin.elim0))
      | none => ACL2.Recursive.Body.base <$>
          oldTermWith P (.call (.primitive .binaryAdd binary twoArgs) (.cons lhs (.cons rhs .nil)))
  | _, .call (name := name) (actuals := actuals) (.external declared) args =>
      match members.resolve name actuals.arity with
      | some f => ACL2.Recursive.Body.call f <$> oldArgsWith P args
      | none => ACL2.Recursive.Body.base <$> oldTermWith P (.call (.external declared) args)
  | _, term => ACL2.Recursive.Body.base <$> oldTermWith P term

/-! Interpretation laws for lowering soundness. -/

/-- What the lowering assumes of the checked source's interpretation `I` and of the old model's
interpretation `interp` of the profile's symbols. CONSP, CDR, CAR, EQ, EQUAL and ENDP are the
corresponding ACL2 object functions wherever the source signature declares them, and `plus`, if the
profile has it, is ACL2's BINARY-+. CONS, EQUAL and BINARY-+ as built-in primitives need no law. -/
structure Laws (P : Profile) (I : Interpretation S)
    (interp : ∀ {n}, P.old.Symbol n → (Fin n → Standard.Object) → Standard.Object) : Prop where
  consp : ∀ (declared : S.arity conspName = some 1) args,
    I ⟨conspName, declared⟩ args = Standard.Object.ofBool (args 0).consp
  cdr : ∀ (declared : S.arity cdrName = some 1) args, I ⟨cdrName, declared⟩ args = (args 0).cdr
  car : ∀ (declared : S.arity carName = some 1) args, I ⟨carName, declared⟩ args = (args 0).car
  eq : ∀ (declared : S.arity eqName = some 2) args,
    I ⟨eqName, declared⟩ args = (args 0).equal (args 1)
  equal : ∀ (declared : S.arity Primitive.equal.name = some 2) args,
    I ⟨Primitive.equal.name, declared⟩ args = (args 0).equal (args 1)
  endp : ∀ (declared : S.arity endpName = some 1) args,
    I ⟨endpName, declared⟩ args = Standard.Object.ofBool (!(args 0).consp)
  plus : ∀ plus, P.plus = some plus → ∀ args, interp plus args = (args 0).binaryAdd (args 1)
  /-- With `calls`, each old symbol the source also declares means the same in both. -/
  old : P.calls = true → ∀ {k} (f : P.old.Symbol k) (declared : S.arity f.val = some k) args,
    I ⟨f.val, declared⟩ args = interp f args := by intro h; cases h

/-- Every body satisfies the trivial call predicate. -/
theorem callsTrue {M : Model P.old} {members : Signature} {n : Nat} (env : Fin n → M.primitives.Value)
    (b : ACL2.Recursive.Body P.old members n) : b.CallsSatisfy M env (fun _ => True) := by
  induction b with
  | ite _ _ _ ihy ihn => exact ⟨fun _ => ihy, fun _ => ihn⟩
  | apply _ _ ih => exact ih
  | _ => trivial

/-- A lowered body run over ACL2 objects, with member calls evaluated by a supplied semantics
`recur`. No termination is assumed: `recur` is any function on member calls. -/
def run (interp : ∀ {n}, P.old.Symbol n → (Fin n → Standard.Object) → Standard.Object)
    {members : Signature} (recur : ACL2.Recursive.Call members Standard.Object → Standard.Object)
    {n : Nat} (env : Fin n → Standard.Object) (b : ACL2.Recursive.Body P.old members n) :
    Standard.Object :=
  b.evalWith (Standard.objectModel P.old interp) env (fun state (_ : True) => recur state)
    (callsTrue P (M := Standard.objectModel P.old interp) env b)

/-- The member-call law: the checked source's interpretation of each block member is `recur`. -/
def MemberLaw (I : Interpretation S) {members : Signature}
    (recur : ACL2.Recursive.Call members Standard.Object → Standard.Object) : Prop :=
  ∀ {k} (f : members.Symbol k) (declared : S.arity f.val = some k) (values : Fin k → Standard.Object),
    I ⟨f.val, declared⟩ values = recur ⟨k, f, values⟩

/-- The guard of a block member at a call state: the source guard table's guard of the member's own
symbol, which the source signature declares at the call's arity, at the call's arguments. -/
def MemberGuard (G : Guards.GuardTable S) {members : Signature}
    (state : ACL2.Recursive.Call members Standard.Object) : Prop :=
  ∃ declared : S.arity state.symbol.val = some state.arity,
    G.external ⟨state.symbol.val, declared⟩ state.args = true

/-! Reached old calls. -/

/-- A property of the old-symbol calls a term reaches. The test of an IF is reached, and each branch
only under the test outcome that selects it; every other subterm is reached. Each `.app` is checked
at its arguments' values. -/
def oldCallsSatisfy {T : Signature} (M : Model T) {n : Nat} (env : Fin n → M.primitives.Value)
    (p : ∀ {k}, T.Symbol k → (Fin k → M.primitives.Value) → Prop) : Term T n → Prop
  | .var _ | .nil | .truth | .int _ => True
  | .app f args => (∀ i, oldCallsSatisfy M env p (args i)) ∧ p f (fun i => (args i).eval M env)
  | .cons x y | .equal x y => oldCallsSatisfy M env p x ∧ oldCallsSatisfy M env p y
  | .car x | .cdr x | .consp x => oldCallsSatisfy M env p x
  | .ite x y z => oldCallsSatisfy M env p x ∧
      (x.eval M env ≠ M.primitives.nil → oldCallsSatisfy M env p y) ∧
      (x.eval M env = M.primitives.nil → oldCallsSatisfy M env p z)

/-- The old calls a body reaches in its tests, base terms and member-call arguments, on the taken
branches. A context term is not included: it is evaluated at the values of recursive results. -/
def bodyOldCallsSatisfy {T R : Signature} (M : Model T) {n : Nat} (env : Fin n → M.primitives.Value)
    (p : ∀ {k}, T.Symbol k → (Fin k → M.primitives.Value) → Prop) : ACL2.Recursive.Body T R n → Prop
  | .base t => oldCallsSatisfy M env p t
  | .call _ args => ∀ i, oldCallsSatisfy M env p (args i)
  | .apply _ args => ∀ i, bodyOldCallsSatisfy M env p (args i)
  | .ite test yes no => oldCallsSatisfy M env p test ∧
      (test.eval M env ≠ M.primitives.nil → bodyOldCallsSatisfy M env p yes) ∧
      (test.eval M env = M.primitives.nil → bodyOldCallsSatisfy M env p no)

/-- The guard of an old-symbol call: the source guard table's guard of the same name, which the
source signature declares at the call's arity, at the call's arguments. -/
def OldGuard (G : Guards.GuardTable S) {P : Profile} {k : Nat} (f : P.old.Symbol k)
    (args : Fin k → Standard.Object) : Prop :=
  ∃ declared : S.arity f.val = some k, G.external ⟨f.val, declared⟩ args = true

/-! The pure CDR-recursive profile, under its original names. -/

/-- Project the old terms of the pure CDR-recursive profile. -/
def oldTerm {raw : Raw} (c : Checked S scope raw) : Option (Term Signature.empty scope.length) :=
  oldTermWith listProfile c

def oldArgs {args : RawArgs} (c : CheckedArgs S scope args) :
    Option (Fin args.arity → Term Signature.empty scope.length) :=
  oldArgsWith listProfile c

/-- Lower a body of the pure CDR-recursive profile: no integers and no BINARY-+. -/
def lowerBody (members : Signature) {raw : Raw} (c : Checked S scope raw) :
    Option (ACL2.Recursive.Body Signature.empty members scope.length) :=
  lowerBodyWith listProfile members c

end Silmaril.Logic.ACL2.Translated.Recursive
