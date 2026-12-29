module

public import Silmaril.Logic.ACL2.Translated.Recursive.Defs
import Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLowering
import Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLoweringGuards
import Silmaril.Proofs.Logic.ACL2.Translated.RecursiveLoweringOldGuards

@[expose] public section

/-!
The two profile cases, pinned. The pure CDR-recursive profile (`oldTerm`, `lowerBody`) rejects
quoted integers and BINARY-+ calls, as it did before the shared lowering. A profile with `integers`
and `plus` accepts them, and a BINARY-+ call is a body context ahead of the old-term fallback.

Soundness of the shared lowering. Under the profile `Laws` (CONSP, CDR, CAR, EQ, EQUAL, ENDP and, if
present, `plus` are the ACL2 object functions), a successful `oldTermWith` evaluates in the object
model of the profile to the checked source's value (`oldTermWith_sound`). Under the `MemberLaw` as
well (the checked interpretation of each block member is a supplied semantics `recur`), a successful
`lowerBodyWith`, run with `recur` for member calls, evaluates to the checked source's value
(`lowerBodyWith_sound`). No termination is assumed: `recur` is any function on member calls, and an
admitted block supplies its total interpretation as `recur`.
-/

namespace Silmaril.Logic.ACL2.Translated.Recursive

variable {S : Signature} {scope : List Name}

theorem oldTerm_integer {value : Int} (c : Checked S scope (.quote (.integer value))) :
    oldTerm c = none := by
  cases c; rfl

theorem lowerBody_integer (members : Signature) {value : Int}
    (c : Checked S scope (.quote (.integer value))) : lowerBody members c = none := by
  cases c; rfl

theorem oldTerm_binaryAdd {lhs rhs : Raw} (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    oldTerm (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) = none :=
  rfl

theorem lowerBody_binaryAdd (members : Signature) {lhs rhs : Raw}
    (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    lowerBody members (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) =
      none :=
  rfl

variable (P : Profile)

theorem oldTermWith_integer {value : Int} (c : Checked S scope (.quote (.integer value)))
    (integers : P.integers = true) : oldTermWith P c = some (.int value) := by
  obtain ⟨old, enabled, plus⟩ := P
  change enabled = true at integers
  subst integers
  cases c
  rfl

/-- With `plus`, a BINARY-+ call is a body context around its two lowered argument bodies. -/
theorem lowerBodyWith_binaryAdd (members : Signature) {plus : P.old.Symbol 2}
    (hplus : P.plus = some plus) {lhs rhs : Raw}
    (named : Primitive.binaryAdd.name = Primitive.binaryAdd.name)
    (binary : (RawArgs.cons lhs (.cons rhs .nil)).arity = 2) (left : Checked S scope lhs)
    (right : Checked S scope rhs) :
    lowerBodyWith P members (.call (.primitive .binaryAdd named binary) (.cons left (.cons right .nil))) =
      (do
        let l ← lowerBodyWith P members left
        let r ← lowerBodyWith P members right
        return .apply (.app plus (Fin.cases (.var (0 : Fin 2)) (Fin.cases (.var 1) Fin.elim0)))
          (Fin.cases l (Fin.cases r Fin.elim0))) := by
  obtain ⟨old, integers, declared⟩ := P
  change old.Symbol 2 at plus
  change declared = some plus at hplus
  subst hplus
  rfl

section Soundness

open Standard

variable (P : Profile) (I : Interpretation S)
  (interp : ∀ {n}, P.old.Symbol n → (Fin n → Object) → Object)

/-- A projected call to an old symbol evaluates to the source's call of that symbol, by the
profile's old-call law. -/
theorem oldCallWith_sound (laws : Laws P I interp) {name : Name} {k n : Nat}
    (declared : S.arity name = some k) (args : Fin k → Term P.old n) (env : Fin n → Object)
    (values : Fin k → Object) (hargs : ∀ i, (args i).eval (objectModel P.old interp) env = values i)
    (t : Term P.old n) (h : oldCallWith P (.external declared) args = some t) :
    t.eval (objectModel P.old interp) env = I ⟨name, declared⟩ values :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.oldCallWith_sound P I interp laws declared args env
    values hargs t h

/-- A successful old-term projection evaluates to the checked source's value. -/
theorem oldTermWith_sound (laws : Laws P I interp) (env : Fin scope.length → Object) {raw : Raw}
    (c : Checked S scope raw) (t : Term P.old scope.length) (h : oldTermWith P c = some t) :
    t.eval (objectModel P.old interp) env = c.eval I env :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.oldTermWith_sound P I interp laws env c t h

theorem oldArgsWith_sound (laws : Laws P I interp) (env : Fin scope.length → Object) {raw : RawArgs}
    (c : CheckedArgs S scope raw) (ts : Fin raw.arity → Term P.old scope.length)
    (h : oldArgsWith P c = some ts) (i : Fin raw.arity) :
    (ts i).eval (objectModel P.old interp) env = c.eval I env i :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.oldArgsWith_sound P I interp laws env c ts h i

/-- A successful body lowering, run with the member semantics `recur`, evaluates to the checked
source's value. -/
theorem lowerBodyWith_sound {members : Signature}
    (recur : ACL2.Recursive.Call members Object → Object) (laws : Laws P I interp)
    (memberLaw : MemberLaw I recur) (env : Fin scope.length → Object) {raw : Raw}
    (c : Checked S scope raw) (b : ACL2.Recursive.Body P.old members scope.length)
    (h : lowerBodyWith P members c = some b) : run P interp recur env b = c.eval I env :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.lowerBodyWith_sound laws env memberLaw c b h

/-- `evalWith` does not depend on which call predicate its evidence is for; so `run` agrees with an
admitted block's own unfolding when `recur` is the block's interpretation. -/
theorem evalWith_irrel {members : Signature} {M : Model P.old} {n : Nat}
    (env : Fin n → M.primitives.Value)
    (g : ACL2.Recursive.Call members M.primitives.Value → M.primitives.Value)
    {p q : ACL2.Recursive.Call members M.primitives.Value → Prop}
    (b : ACL2.Recursive.Body P.old members n) (hp : b.CallsSatisfy M env p)
    (hq : b.CallsSatisfy M env q) :
    b.evalWith M env (fun state (_ : p state) => g state) hp =
      b.evalWith M env (fun state (_ : q state) => g state) hq :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.evalWith_irrel P env g b hp hq

/-- Guard bridge: a successful body lowering whose checked guard obligations hold satisfies, at
every recursive call on the taken branches, the source guard table's guard of the member's own
symbol at the call's arguments (`MemberGuard`). Only the profile laws are assumed; no member law and
no closure over descendant calls. -/
theorem lowerBodyWith_guards {members : Signature} (laws : Laws P I interp) (G : Guards.GuardTable S)
    (env : Fin scope.length → Object) {raw : Raw} (c : Checked S scope raw)
    (b : ACL2.Recursive.Body P.old members scope.length) (h : lowerBodyWith P members c = some b)
    (obligations : Guards.obligation I G env c = true) :
    b.CallsSatisfy (objectModel P.old interp) env (MemberGuard G) :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.lowerBodyWith_guards G env laws c b h obligations

/-- Old-call bridge: a successful body lowering whose checked guard obligations hold satisfies, at
every old-symbol call it reaches outside contexts (`bodyOldCallsSatisfy`), the source guard table's
guard of that name at the call's arguments (`OldGuard`). IF branches count only under their test
outcome. A context term, evaluated at recursive results, is not covered; nor is BINARY-+ under
`plus`, whose guard is the primitive's, hence `P.plus = none`. The guard is the source guard table's
at the source evaluation's values; worlds carry no guard table. -/
theorem lowerBodyWith_oldGuards {members : Signature} (laws : Laws P I interp) (noPlus : P.plus = none)
    (G : Guards.GuardTable S) (env : Fin scope.length → Object) {raw : Raw} (c : Checked S scope raw)
    (b : ACL2.Recursive.Body P.old members scope.length) (h : lowerBodyWith P members c = some b)
    (obligations : Guards.obligation I G env c = true) :
    bodyOldCallsSatisfy (objectModel P.old interp) env (fun f args => OldGuard G (P := P) f args) b :=
  Proofs.Logic.ACL2.Translated.RecursiveLowering.lowerBodyWith_oldGuards G env laws noPlus c b h
    obligations

end Soundness

end Silmaril.Logic.ACL2.Translated.Recursive
