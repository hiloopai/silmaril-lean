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

def prover (t : Surface.Target) : Bool := t matches .hol | .isabelle

/-- A selected Num printer with an empty backend head applied to the
single formal. Both the stored specification and the printed result
type must agree with the designated conversion. This identifies an
obligation, without interpreting the backend text. -/
inductive NumeralPrinter (t : Surface.Target) (s : Scope) : Surface.DeclNode → Symbol → Prop where
  | intro {k : Scalar.Number} {dst id x y ann spec sig a b c d} :
      prover t = true → selected t (.only [dst]) = true → s.path = ["Num"] →
      s.key id.val = (Scalar.External.fromNumeral k).key →
      s.visible.Resolves [id.val] (Scalar.External.fromNumeral k).key →
      s.exports.symbols.sources.lookup (Scalar.External.fromNumeral k).key = some (.spec spec none sig) →
      SpecifiesExternal s.visible s.path (.scalar (.fromNumeral k)) (.spec spec none sig) →
      x.val ≠ "" → s.visible.constructorAt [x.val] = none → y.val = x.val →
      TypeIn s.visible [] ann.val k.ty →
      NumeralPrinter t s (.directive (.termRep dst .function ⟨id, []⟩ [x]
        (.replacement ⟨a, .typed ⟨b, .app ⟨c, .backend ""⟩ ⟨d, .ident ⟨y, []⟩⟩⟩ ann⟩)))
        (.scalar (.fromNumeral k))

def numeralPrinter? (t : Surface.Target) (s : Scope) :
    (d : Surface.Decl) → (e : Symbol) → Option (PLift (NumeralPrinter t s d.val e))
  | ⟨_, .directive (.termRep dst .function ⟨id, []⟩ [x]
        (.replacement ⟨_, .typed ⟨_, .app ⟨_, .backend text⟩ ⟨_, .ident ⟨y, []⟩⟩⟩ ann⟩))⟩,
      .scalar (.fromNumeral k) => do
    let e := Scalar.External.fromNumeral k
    if shape : prover t = true ∧ selected t (.only [dst]) = true ∧ text = "" ∧ s.path = ["Num"] ∧
        s.key id.val = e.key ∧ x.val ≠ "" ∧ s.visible.constructorAt [x.val] = none ∧ y.val = x.val then
      let ⟨key, resolved⟩ ← (s.visible.resolve id.span [id.val]).toOption
      match site : s.exports.symbols.sources.lookup e.key with
      | some (.spec spec none ty) =>
        let ⟨sig, hsig⟩ ← (signatureIn s.visible (1 + ty.body.span.stop.offset - ty.body.span.start.offset) ty).toOption
        let ⟨result, hresult⟩ ← (lowerTypeIn s.visible [] (1 + ann.span.stop.offset - ann.span.start.offset) ann).toOption
        letI := sameScheme
        if valid : key = e.key ∧ s.key spec.val = e.key ∧ sig.scheme = e.scheme ∧ result = k.ty then
          have mem : e ∈ Scalar.externals := by cases k <;> decide
          return ⟨by
            obtain ⟨ht, on, rfl, owner, name, nonempty, binder, same⟩ := shape
            exact .intro ht on owner name (valid.1 ▸ resolved) site
              (.intro (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) valid.2.1 hsig valid.2.2.1)
              nonempty binder same (valid.2.2.2 ▸ hresult)⟩
        else none
      | _ => none
    else none
  | _, _ => none

/-- Lexical dispatch guard. The library installer still checks the live
symbol lookup, operand use and duplicate representations. -/
def numeralPrinter (t : Surface.Target) (s : Scope) (d : Surface.Decl) (e : Symbol) : Bool :=
  (numeralPrinter? t s d e).isSome

theorem numeralPrinter_sound {t s d e} (h : numeralPrinter t s d e = true) :
    NumeralPrinter t s d.val e :=
  ((numeralPrinter? t s d e).get h).down

end Silmaril.Logic.Lem.Library.Adapter
