module

public import Silmaril.Logic.ACL2.Translated.Defs

@[expose] public section

/-!
Convert checked translated terms into the core `Term` syntax used by `Books` admission.

Lambdas become simultaneous substitutions. CONS, EQUAL and IF map to the core constructors.
External calls map to applications of their declared symbols. BINARY-+ maps to an application
only when the signature declares it with arity two; the core syntax has no arithmetic of its
own. A quotation converts only if it is NIL, T, an integer, or a cons of such quotations, since
the core syntax has no other literals. Every other term is rejected with `none`.
-/

namespace Silmaril.Logic.ACL2.Translated.Admission

open Standard

/-- A quoted object as a core term: only NIL, T, integers and their conses. -/
def objectTerm {S : Signature} {n : Nat} : Object → Option (Term S n)
  | .cons head tail => return .cons (← objectTerm head) (← objectTerm tail)
  | .rational q => if Object.integer q.num = .rational q then some (.int q.num) else none
  | value => if value = Object.nil then some .nil else if value = Object.truth then some .truth else none

variable {S : Signature}

mutual
  def toTerm {scope : List Name} : {raw : Raw} → Checked S scope raw → Option (Term S scope.length)
    | _, .var slot _ => some (.var slot)
    | _, .quote value _ => objectTerm value
    | _, .ite test yes no => return .ite (← toTerm test) (← toTerm yes) (← toTerm no)
    | _, .call (.primitive op _ binary) args => do
        let args ← toArgs args
        let first := args (Fin.cast binary.symm 0)
        let second := args (Fin.cast binary.symm 1)
        match op with
        | .cons => return .cons first second
        | .equal => return .equal first second
        | .binaryAdd =>
            if declared : S.arity Primitive.binaryAdd.name = some 2 then
              return .app ⟨Primitive.binaryAdd.name, declared⟩ fun i => args (Fin.cast binary.symm i)
            else none
    | _, .call (.external declared) args => return .app ⟨_, declared⟩ (← toArgs args)
    | _, .lambda _ arity body args => do
        let body ← toTerm body
        let args ← toArgs args
        return body.subst fun i => args (i.cast arity)

  def toArgs {scope : List Name} : {raw : RawArgs} → CheckedArgs S scope raw →
      Option (Fin raw.arity → Term S scope.length)
    | _, .nil => some Fin.elim0
    | _, .cons head tail => return Fin.cases (← toTerm head) (← toArgs tail)
end

/-- An interpretation gives a declared BINARY-+ the standard object sum. -/
def AddLaw (I : Interpretation S) : Prop :=
  ∀ (declared : S.arity Primitive.binaryAdd.name = some 2) (args : Fin 2 → Object),
    I ⟨_, declared⟩ args = (args 0).binaryAdd (args 1)

end Silmaril.Logic.ACL2.Translated.Admission
