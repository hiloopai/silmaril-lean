module

public import Silmaril.Logic.HOL4.Definition.Thms
public import Silmaril.Logic.HOL4.Connectives
public meta import Lean.Elab.Command

/-! # Scoped notation for typed HOL4 terms and certified Lean implementations -/

namespace Silmaril.Logic.HOL4

public meta section

open Lean

declare_syntax_cat hol4Term
syntax:max ident : hol4Term
syntax:max "(" hol4Term ")" : hol4Term
syntax:max "[" term "]" : hol4Term
syntax:70 hol4Term:70 ppSpace hol4Term:71 : hol4Term
syntax:50 hol4Term:51 " = " hol4Term:51 : hol4Term
syntax:35 hol4Term:36 " ∧ " hol4Term:35 : hol4Term
syntax:25 hol4Term:26 " → " hol4Term:25 : hol4Term
syntax:lead "∃ " ident+ ", " hol4Term : hol4Term
syntax:lead "fun " ident+ " => " hol4Term : hol4Term
syntax:lead "∀ " ident+ ", " hol4Term : hol4Term

private partial def quoteTerm (ctx : List Name) (t : TSyntax `hol4Term) :
    MacroM (TSyntax `term) := do
  match t with
  | `(hol4Term| $x:ident) =>
      let some i := ctx.idxOf? x.getId
        | Macro.throwErrorAt x "unbound HOL4 variable (splice a resolved term with [term])"
      let mut v ← `(Var.here)
      for _ in [:i] do
        v ← `(Var.there $v)
      `(Term.var $v)
  | `(hol4Term| ($body)) => quoteTerm ctx body
  | `(hol4Term| [$value:term]) => return value
  | `(hol4Term| $f:hol4Term $x:hol4Term) =>
      `(Term.app $(← quoteTerm ctx f) $(← quoteTerm ctx x))
  | `(hol4Term| $x:hol4Term = $y:hol4Term) =>
      `(Term.eq $(← quoteTerm ctx x) $(← quoteTerm ctx y))
  | `(hol4Term| $x:hol4Term ∧ $y:hol4Term) =>
      `(Term.conj $(← quoteTerm ctx x) $(← quoteTerm ctx y))
  | `(hol4Term| $x:hol4Term → $y:hol4Term) =>
      `(Term.implies $(← quoteTerm ctx x) $(← quoteTerm ctx y))
  | `(hol4Term| ∃ $xs:ident*, $body) =>
      let names := xs.toList.reverse.map (·.getId)
      let mut result ← quoteTerm (names ++ ctx) body
      for _ in names do
        result ← `(Term.ex _ $result)
      return result
  | `(hol4Term| fun $xs:ident* => $body) =>
      let names := xs.toList.reverse.map (·.getId)
      let mut result ← quoteTerm (names ++ ctx) body
      for _ in names do
        result ← `(Term.lam _ $result)
      return result
  | `(hol4Term| ∀ $xs:ident*, $body) =>
      let names := xs.toList.reverse.map (·.getId)
      let mut result ← quoteTerm (names ++ ctx) body
      for _ in names do
        result ← `(Term.all _ $result)
      return result
  | _ => Macro.throwUnsupported

/-- The expected HOL4 type supplies binder types. An identifier refers to
the nearest binder. A splice must typecheck in the current context. -/
scoped macro "hol4%[" t:hol4Term "]" : term => quoteTerm [] t

/-- Name slots of an existing context in binder order (nearest last). -/
scoped macro "hol4%[" xs:ident+ " ⊢ " t:hol4Term "]" : term =>
  quoteTerm (xs.toList.reverse.map (·.getId)) t

/-- For concrete names and signatures the elaborator checks freshness.
Use the structure directly when these checks require explicit proofs. -/
scoped macro "hol4_def%[" thy:str "$" name:str ":" s:term ":=" body:hol4Term "]" : term =>
  `(Definition.mk ⟨$thy, $name⟩ (by decide) (by rfl) $s hol4%[$body])

/-- Declare a Lean function and require a kernel-checked proof of agreement
at every model and ground substitution. -/
scoped macro "hol4_native " fn:ident " for " d:term " := " impl:term " with " proof:term :
    command => do
  let agrees := mkIdent (fn.getId ++ `agrees)
  `(def $fn : Definition.Native $d := $impl
    theorem $agrees : $fn = Definition.meaning $d := $proof)

end
end Silmaril.Logic.HOL4
