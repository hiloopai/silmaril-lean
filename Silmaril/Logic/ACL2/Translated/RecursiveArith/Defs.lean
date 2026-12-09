module

public import Silmaril.Logic.ACL2.Translated.Recursive.Defs

@[expose] public section

/-!
Recursive bodies with a BINARY-+ context.

`Translated.Recursive.lowerBody`, the pure CDR-recursive profile, lowers over the empty old
signature, with no integer literals and no BINARY-+, so a proper-list count
`(binary-+ '1 (f (cdr x)))` does not lower. The recursive IR itself already allows any pure context:
`Body.apply` takes an old-signature term with holes for its argument bodies, and the termination
certificate checks every argument body on the current branch path.

`arithProfile` is the shared lowering (`Translated.Recursive.lowerBodyWith`) over `oldSignature`,
which declares only BINARY-+, with quoted integers and `plus`. It adds two cases to the pure profile:

* a quoted integer is the core term `.int`;
* a BINARY-+ call is the old term `.app plus`, and in a body the context `.app plus [□, □]` around
  its two lowered argument bodies, in the same way as CONS.

Recursive calls stay calls of block members whose arguments are old terms, so a recursive call
nested in another recursive call's argument does not lower. A model of `oldSignature` must interpret
`plus`; `plusLaw` states the intended ACL2 meaning.
-/

namespace Silmaril.Logic.ACL2.Translated.RecursiveArith

open Translated.Recursive (Profile oldTermWith oldArgsWith lowerBodyWith)

/-- The old signature of the lowered bodies: BINARY-+ only. -/
def oldSignature : Signature := Signature.empty.add Primitive.binaryAdd.name 2

def plus : oldSignature.Symbol 2 := ⟨Primitive.binaryAdd.name, rfl⟩

/-- The pure CDR-recursive profile with quoted integers and BINARY-+. -/
def arithProfile : Profile := ⟨oldSignature, true, some plus, false⟩

variable {S : Signature} {scope : List Name}

def oldTerm {raw : Raw} (c : Checked S scope raw) : Option (Term oldSignature scope.length) :=
  oldTermWith arithProfile c

def oldArgs {args : RawArgs} (c : CheckedArgs S scope args) :
    Option (Fin args.arity → Term oldSignature scope.length) :=
  oldArgsWith arithProfile c

/-- Lower a body with a BINARY-+ context. A caller using ENDP must establish its logical complement
law for CONSP, as for `Translated.Recursive.lowerBody`. -/
def lowerBody (members : Signature) {raw : Raw} (c : Checked S scope raw) :
    Option (Recursive.Body oldSignature members scope.length) :=
  lowerBodyWith arithProfile members c

/-- The intended meaning of `plus` in an old model over ACL2 objects: ACL2's BINARY-+. -/
def plusLaw (M : Model oldSignature) (binaryAdd : M.primitives.Value → M.primitives.Value →
    M.primitives.Value) : Prop :=
  ∀ args : Fin 2 → M.primitives.Value, M.interpret plus args = binaryAdd (args 0) (args 1)

end Silmaril.Logic.ACL2.Translated.RecursiveArith
