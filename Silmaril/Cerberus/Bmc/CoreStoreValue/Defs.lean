module

public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.CoreStoreValue

open Core Core.Dynamics

abbrev TypedPure := Pexpr Codec.wireModel BaseType Sym
abbrev StoreSyntax (a : Type) := PolarizedAction Codec.wireModel a BaseType Sym

/-- Erase only the base-type annotation of the two admitted operand shapes.
Annotations, symbol keys and the loaded integer literal are unchanged. -/
inductive ErasesValue : TypedPure → PE → Prop where
  | literal (ann : List Annot) (n : Int) :
      ErasesValue (.mk ann (.loaded .integer) (.val (.loaded (.specified (.integer n)))))
        (.mk ann () (.val (.loaded (.specified (.integer n)))))
  | symbol (ann : List Annot) (s : Sym) :
      ErasesValue (.mk ann (.loaded .integer) (.sym s)) (.mk ann () (.sym s))

/-- A normalized store of a basic signed integer, with a checked value operand.
The pointer and C type are only inspected for syntax, not evaluated. -/
inductive StoreOperand {a : Type} : StoreSyntax a → PE → Prop where
  | store (pol : Core.Polarity) (loc : Loc) (aAnn : a) (locking : Bool)
      (typeAnn cAnn ptrAnn : List Annot) (rank : IntegerBaseType) (ptrTy : BaseType)
      (ptr : Sym) (mo : MemoryOrder) {rhs : TypedPure} {p : PE} : ErasesValue rhs p →
      StoreOperand (.mk pol (.mk loc aAnn (.store locking
        (.mk typeAnn .ctype (.val (.ctype (.mk cAnn (.basic (.integer (.signed rank)))))))
        (.mk ptrAnn ptrTy (.sym ptr)) rhs mo))) p

def eraseValue : TypedPure → Option PE
  | .mk ann (.loaded .integer) (.val (.loaded (.specified (.integer n)))) =>
      some (.mk ann () (.val (.loaded (.specified (.integer n)))))
  | .mk ann (.loaded .integer) (.sym s) => some (.mk ann () (.sym s))
  | _ => none

/-- Check the normalized scalar store before evaluating its RHS. No cast,
truncation, range test or memory operation is added. -/
def operand {a : Type} : StoreSyntax a → Option PE
  | .mk _ (.mk _ _ (.store _
      (.mk _ .ctype (.val (.ctype (.mk _ (.basic (.integer (.signed _)))))))
      (.mk _ _ (.sym _)) rhs _)) => eraseValue rhs
  | _ => none

/-- Use the existing Core pure evaluator in the supplied concrete environment
at this occurrence. A successful result is a *specified* loaded integer; a
missing symbol or any other runtime value is rejected. -/
def evaluate {a : Type} (file : Program) (env : Env) (act : StoreSyntax a) : Option Int := do
  let p ← operand act
  match evalUpdate ∅ 1 file p env with
  | .ok (.loaded (.specified (.integer n))) => some n
  | _ => none

end Silmaril.Cerberus.Bmc.CoreStoreValue
