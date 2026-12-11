module

public import Silmaril.Logic.Lem.Directives.Linker.Whole.LibrarySites.Thms
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Library.Structural.Printers
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Extrema

/-! # Scoped requests for theory imports and external type constructors -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
open Core Elaboration Library

/-- Check an entire import group against the existing module policies.
This requests theories but grants no exports or native name resolution. -/
def Imports (t : Surface.Target) (owner : Key) (names : List String) (p : Publication) : Prop :=
  (p = Adapter.importSite ∧
    (Adapter.theoryImports t owner = some names ∨ Word.theoryImports t owner = some names ∨
     Structural.imports t owner = some names ∨ Collections.imports t owner = some names ∨
     ((t == .hol) ∧ owner = ["Num_extra"] ∧ names = ["ASCIInumbersTheory"]))) ∨
  (p = Lists.importPub names ∧ names ∈ Lists.imports t owner)

instance (t owner names p) : Decidable (Imports t owner names p) := by unfold Imports; infer_instance

/-- The fixed literal in an Isabelle word type is separate from any
ordinary type arguments. Omitted type formals on sum and map are implicit. -/
abbrev Token := String × Option Nat

inductive TypeForm (t : Surface.Target) (s : Scope) (id : Surface.Path) :
    List Surface.Param → Surface.TypeNode → Token → Signature → Publication → Prop where
  | number {rhs op} : s.path = ["Num"] → id.rest = [] →
      Numbers.Printers.typeToken t id.root.val = some op → Numbers.Printers.typeBody rhs = some op →
      TypeForm t s id [] rhs op ⟨[], Numbers.Printers.sourceType id.root.val⟩ (Numbers.Printers.typeSite id.root.val)
  | string : s.path = ["String"] → id.rest = [] → id.root.val ∈ ["char", "string"] →
      TypeForm t s id [] (.backend id.root.val []) (id.root.val, none)
        ⟨[], Scalar.atom [] id.root.val⟩ (Lists.typePublication id.root.val)
  | maybe {x l} : s.path = Structural.Maybe.head.modulePath → s.visible.typeAt (components id) = some Structural.Maybe.head →
      TypeForm t s id [.ty x] (.backend "option" [⟨l, .var x.val⟩]) ("option", none)
        ⟨[x.val], Structural.Maybe.ty (.param 0)⟩ (Structural.Site.ty .maybe).publication
  | either : s.path = Structural.Either.head.modulePath → s.visible.typeAt (components id) = some Structural.Either.head →
      TypeForm t s id [] (.backend "sum" []) ("sum", none)
        ⟨["a", "b"], Structural.Either.ty (.param 0) (.param 1)⟩ (Structural.Site.ty .either).publication
  | map {text} : s.path = ["Map"] → s.visible.typeAt (components id) = some Collections.mapHead → Collections.mapToken t = some text →
      TypeForm t s id [] (.backend text []) (text, none)
        ⟨["k", "v"], Collections.mapTy (.param 0) (.param 1)⟩ Collections.mapSite
  | ordering : (t == .hol) → s.path = OrderingTokens.head.modulePath → OrderingTokens.Declared s.visible →
      s.visible.typeAt (components id) = some OrderingTokens.head →
      TypeForm t s id [] (.backend "ordering" []) ("ordering", none) OrderingTokens.sig (annotateKey OrderingTokens.key)

structure TypeRequest (t : Surface.Target) (s : Scope) (id : Surface.Path) (xs : List Surface.Param)
    (rhs : Surface.TypeNode) (p : Publication) where
  op : Token
  source : Signature
  form : TypeForm t s id xs rhs op source p
  typed : TypeIn s.visible source.params (appliedSource id source.params) source.result

abbrev Types := Option Nat → LibrarySites.Carriers

variable {t : Surface.Target} {s : Scope} {id : Surface.Path} {xs : List Surface.Param}
  {rhs : Surface.TypeNode} {p : Publication} (a : TypeRequest t s id xs rhs p)

/-- The same token and literal must have one interpretation for all
occurrences. Even an unresolved placeholder is preserved in the request. -/
def TypeRequest.Agrees (K : Types) (D : TypeModel) : Prop :=
  K a.op.2 t a.op.1 a.source.params.length = some (fun δ => @Ty.denote _ D δ a.source.result)

theorem TypeRequest.inst {K : Types} {D : TypeModel} (h : a.Agrees K D)
    {n} (σ : Fin a.source.params.length → Ty n) (δ : TyEnv n) :
    letI := D
    (K a.op.2 t a.op.1 a.source.params.length).map (fun op => op (fun i => (σ i).denote δ)) =
      some ((a.source.result.subst σ).denote δ) := by
  let _ := D
  rw [h, Option.map_some, Ty.denote_subst]

theorem TypeRequest.after {w v : World} {K : Types} (h : a.Agrees K w.types) (tail : Extension w v) :
    a.Agrees K v.types := by rw [tail.types_eq]; exact h

def form? (t : Surface.Target) (s : Scope) (id : Surface.Path) (xs : List Surface.Param)
    (rhs : Surface.TypeNode) : Option {r : Token × Signature × Publication // TypeForm t s id xs rhs r.1 r.2.1 r.2.2} :=
  match xs, rhs with
  | [.ty x], .backend text [⟨l, .var y⟩] =>
    if h : s.path = Structural.Maybe.head.modulePath ∧ text = "option" ∧ y = x.val ∧
        s.visible.typeAt (components id) = some Structural.Maybe.head then
      some ⟨(_, _, _), h.2.1.symm ▸ h.2.2.1.symm ▸ TypeForm.maybe (x := x) (l := l) h.1 h.2.2.2⟩
    else none
  | [], rhs =>
    if h : s.path = ["Num"] ∧ id.rest = [] then
      match op : Numbers.Printers.typeToken t id.root.val with
      | some tok =>
        if b : Numbers.Printers.typeBody rhs = some tok then some ⟨(_, _, _), .number h.1 h.2 op b⟩
        else none
      | none => none
    else match rhs with
      | .backend text [] =>
        if h : s.path = ["String"] ∧ id.rest = [] ∧ id.root.val ∈ ["char", "string"] ∧ text = id.root.val then
          some ⟨(_, _, _), h.2.2.2.symm ▸ TypeForm.string h.1 h.2.1 h.2.2.1⟩
        else if h : s.path = Structural.Either.head.modulePath ∧ text = "sum" ∧
            s.visible.typeAt (components id) = some Structural.Either.head then
          some ⟨(_, _, _), h.2.1.symm ▸ TypeForm.either h.1 h.2.2⟩
        else if h : s.path = ["Map"] ∧ s.visible.typeAt (components id) = some Collections.mapHead ∧
            Collections.mapToken t = some text then
          some ⟨(_, _, _), TypeForm.map h.1 h.2.1 h.2.2⟩
        else if h : (t == .hol) ∧ s.path = OrderingTokens.head.modulePath ∧
            OrderingTokens.Declared s.visible ∧ s.visible.typeAt (components id) = some OrderingTokens.head ∧
            text = "ordering" then
          some ⟨(_, _, _), h.2.2.2.2.symm ▸ TypeForm.ordering h.1 h.2.1 h.2.2.1 h.2.2.2.1⟩
        else none
      | _ => none
  | _, _ => none

def type? (t : Surface.Target) (s : Scope) (id : Surface.Path) (xs : List Surface.Param)
    (rhs : Surface.TypeNode) (p : Publication) : Option (TypeRequest t s id xs rhs p) := do
  let ⟨(tok, sig, expected), h⟩ ← form? t s id xs rhs
  let src := appliedSource id sig.params
  let ⟨b, hb⟩ ← (lowerTypeIn s.visible sig.params (sig.params.length + 3) ⟨id.root.span, src⟩).toOption
  if ok : b = sig.result ∧ expected = p then return ⟨tok, sig, ok.2 ▸ h, ok.1 ▸ hb⟩ else none

end Silmaril.Logic.Lem.Directives.Linker.Whole.Printers
