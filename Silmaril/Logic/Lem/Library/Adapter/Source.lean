module

public import Silmaril.Logic.Lem.Library.Adapter.Symbols

/-! # Matching an external interpretation to a scoped source specification -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Scalar
open Core Elaboration

/-- Num's types are declarations, not ambient names. -/
inductive Declares (owner : Key) : Surface.TypeDef → TypeCtor → Prop where
  | intro {x} : owner = ["Num"] → x.val ∈ ["natural", "int", "integer"] →
      Declares owner ⟨x, [], none, .opaque⟩ (head owner x.val)

def opaque? (owner : Key) : (d : Surface.TypeDef) → Option {c // Declares owner d c}
  | ⟨x, [], none, .opaque⟩ =>
    if h : owner = ["Num"] ∧ x.val ∈ ["natural", "int", "integer"] then
      some ⟨head owner x.val, .intro h.1 h.2⟩
    else none
  | _ => none

end Silmaril.Logic.Lem.Library.Scalar

namespace Silmaril.Logic.Lem.Library.Adapter
open Core Elaboration

def externals : List Symbol := .failwith :: Scalar.externals.map .scalar

/-- Only a scoped val at the exact scheme introduces an external. No
backend quotation or unqualified use is evidence for this rule. -/
inductive SpecifiesExternal (ns : Namespace) (owner : Key) (e : Symbol) : Surface.DeclNode → Prop
  | intro {x ty sig} : e ∈ externals → owner ++ [x.val] = e.key →
      SpecifiesIn ns ty sig → sig.scheme = e.scheme → SpecifiesExternal ns owner e (.spec x none ty)

/-- A parsed nullary head and a scalar head can have propositionally
equal argument vectors. Keep their equality proof out of the decision's
data so kernel replay does not need to reduce a cast by funext. -/
def sameScheme : DecidableEq Scheme
  | ⟨n, a⟩, ⟨m, b⟩ =>
    if h : n = m then by
      subst m
      exact decidable_of_iff (a = b) (by simp)
    else isFalse (fun eq => h (congrArg Scheme.arity eq))

def checkSpec (ns : Namespace) (owner : Key) (fuel : Nat) (d : Surface.Decl) :
    Check {e // SpecifiesExternal ns owner e d.val} :=
  match d with
  | ⟨_, .spec x none ty⟩ => do
    let ⟨sig, spec⟩ ← signatureIn ns fuel ty
    match found : externals.find? (fun e => e.key == owner ++ [x.val]) with
    | some e =>
      letI := sameScheme
      if h : owner ++ [x.val] = e.key ∧ sig.scheme = e.scheme then
        return ⟨e, .intro (List.mem_of_find?_eq_some found) h.1 spec h.2⟩
      else reject x.span "no matching external library signature"
    | none => reject x.span "unknown external library symbol"
  | _ => reject d.span "expected an external library specification"

end Silmaril.Logic.Lem.Library.Adapter
