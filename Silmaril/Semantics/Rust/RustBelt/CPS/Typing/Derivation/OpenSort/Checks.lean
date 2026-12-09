module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.OpenSort.Substitution.Thms

import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.PackedType.Recursive.Checks

@[expose] public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.Example

open Iris Lifetime Packed OpenSort

variable {GF : BundledGFunctors} [TypeG GF]

abbrev Source : List VarSort := [.val, .lft, .type]
abbrev Target : List VarSort := [.lft, .type, .val]

def sourceFunction : Ty Source :=
  let selected : LftTerm (lfts Source 1) := .var .here
  let captured : LftTerm (lfts Source 1) := .var (.there (.there .here))
  let payload : Ty (lfts Source 1) := .var (.there (.there (.there .here)))
  let recursive := Ty.recursiveData (.shared selected .self) (.shared selected .self)
  .function 1 (.cons (.product (.cons payload (.cons recursive .nil))) .nil)
    (.shared captured payload)
    [(.var .here, .var (.there .here)),
     (.var (.there .here), .var (.there (.there (.there .here))))]

def mixedSubstitution : Substitution Source Target
  | _, .here => Atom.var (.there (.there .here))
  | _, .there .here => Atom.var .here
  | _, .there (.there .here) => Ty.shared (.var .here) (.var (.there .here))
  | _, .there (.there (.there i)) => nomatch i

def sourceResource : Resource Source :=
  .blocked (.offset (.root (.var .here)) 2) (.var (.there .here)) sourceFunction

noncomputable def expectedSignature (env : Env GF Target) (selected : Lft) : FunctionParams GF 1 :=
  let captured := env.lookup (Var.here (s := .lft))
  let payload := env.lookup (.there (Var.here (s := .type)))
  let substituted := TypeMeaning.borrowed captured (sharedRef captured payload.ty) payload
  let recursive := recursiveMeaning (GF := GF) (.shared selected .self) (.shared selected .self)
  let pair : TypeMeaning GF :=
    ⟨packedProduct [substituted.ty, recursive.ty], aggregateRequirements [substituted, recursive]⟩
  let result := TypeMeaning.borrowed captured (sharedRef captured substituted.ty) substituted
  functionParams (fun call => [(call, selected), (selected, captured)]) #v[pair] result

/-- Simultaneously move the value path and captured lifetime, and replace the
free type with a shared reference. Both occurrences of the substituted
borrow still use the captured lifetime inside the callable. The recursive
argument uses the selected lifetime, and the fresh call lifetime appears
only in the declared and generated external edges. -/
theorem mixed_resource_subst (env : Env GF Target) :
    (sourceResource.subst mixedSubstitution).interp env =
      TypeCtxEntry.blocked
        (.binOp .offset (env.lookup (.there (.there (Var.here (s := .val))))).toExpr (.lit (.int 2)))
        (env.lookup (Var.here (s := .lft)))
        (packedFunction (fun (locals : Vector Lft 1) => expectedSignature env locals.head)).own := by
  rw [Resource.interp_subst]
  rfl

example (env : Env GF Target) :
    (sourceResource.subst mixedSubstitution).interp env =
      sourceResource.interp (mixedSubstitution.environment env) :=
  sourceResource.interp_subst mixedSubstitution env

example (env : Env GF Source) (value : Value) :
    (sourceFunction.rename (fun i => Var.there i)).interp (env.extend (s := .val) value) =
      sourceFunction.interp env :=
  sourceFunction.interp_weaken (b := .val) env value

def staticRecursive : Ty [] :=
  let lifetime : LftTerm [] := .literal static
  .recursiveData (.shared lifetime .self) (.shared lifetime .self)

example : (staticRecursive.interp (Env.empty (GF := GF))).ty = sharedRecursive static := rfl

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OpenSort.Example
