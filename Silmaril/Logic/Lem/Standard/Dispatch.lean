module

public import Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Library.Basic.Defs
public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Library.Structural.Adapter
public import Silmaril.Logic.Lem.Library.Collections.Adapter.Defs
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Executable
public import Silmaril.Logic.Lem.Numeric.Adapter.Defs

/-! # Shared carriers and precedence of typed replacements over printer metadata -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard

open Core Elaboration
variable {t : Surface.Target}

/-- Move only the primitive inclusion across a carrier equality. Casting
the entire adapter prevents kernel reduction even for forms it declines. -/
def atCarriers {D E : TypeModel} {a : Rules} (f : Adapter a D) (h : D = E) :
    {g : Adapter a E // g = cast (congrArg (Adapter a) h) f} :=
  let g : Adapter a E := fun r i =>
    let j : Component a r D := { i with primitives := (h.symm ▸ i.primitives) }
    let k := f r j
    { plan := k.plan
      install w hr hd := k.install w hr (hd.trans h.symm)
      installStep w hr hd := k.installStep w hr (hd.trans h.symm)
      expression w hr hd := k.expression w hr (hd.trans h.symm) }
  ⟨g, by cases h; rfl⟩

def Prepared.library (p : Prepared t) :
    {a : Adapter (Library.Adapter.rules t p.types) p.types // a = Library.Adapter.adapterAt t p.scalars} :=
  atCarriers (Library.Adapter.adapter t p.types) p.scalars.eq_types

/-- HOL4 leaves signed division at zero unspecified. Pin one admissible
completion, with quotient zero and remainder equal to the dividend. -/
def holNumbers := Library.Numbers.Profile.hol (fun _ => 0) id

/-- Use the published operation lists. Allocation of the opaque word heads
belongs to the datatype pass, so this catalogue makes no type proposals. -/
def Prepared.numbers (p : Prepared t) : Library.Numbers.Catalogue (Library.Numbers.Rational.types p.types) :=
  { target := t, opaqueNames := []
    operations := match t with
      | .hol => (Library.Numbers.Rational.catalogue holNumbers (0 : Rat) p.types).operations
      | .isabelle => (Library.Numbers.Rational.catalogue .isabelle () p.types).operations
      | _ => [] }

def Prepared.numberAdapter (p : Prepared t) : Adapter p.numbers.rules p.types :=
  (atCarriers p.numbers.adapter p.rationals.eq_types).val

def Prepared.wordRules (p : Prepared t) := Library.Word.rules p.backend (wordProfile p.size) p.types

def Prepared.wordAdapter (p : Prepared t) :
    {a : Adapter p.wordRules p.types // a = Library.Word.adapterAt p.backend _ p.machine} :=
  atCarriers (Library.Word.adapter p.backend (wordProfile p.size) p.types) p.machine.eq_types

/-- Never give mword a width by guessing. Fixed Word operations do not
require the Machine_word file or a phantom type. -/
def Prepared.wordDispatch (p : Prepared t) : Adapter p.wordRules p.types :=
  fun r i =>
    let hooks := p.wordAdapter.val r i
    { hooks with plan := fun target s d => do
        let result ← hooks.plan target s d
        if s.path == ["Machine_word"] && p.size.isNone then
          return reject d.span "Machine_word requires a declared positive width"
        return result }

def Prepared.collections (p : Prepared t) : Library.Collections.Supply p.types :=
  Library.Collections.Carriers.executable ⟨p.sets, p.maps⟩ t p.results?

def Prepared.numeric (p : Prepared t) :
    {a : Adapter (Numeric.Adapter.rules t p.types) p.types // a = Numeric.Adapter.adapterAt t p.types p.vectors} :=
  atCarriers (Numeric.Adapter.adapter t p.types) p.vectors

/-- Symbolic bodies resolve against a frame, without the policy's dictionary
insertion. Check free references in that fragment before publishing a family.
A method's lowered dictionary parameter cannot be supplied as a source argument. -/
def numericNamesOK (ns : Namespace) : Nat → List String → Surface.ExprNode → Bool
  | 0, _, _ => false
  | fuel+1, locals, node =>
    let go := numericNamesOK ns fuel locals
    match node with
    | .ident path => locals.contains path.root.val || !Classes.Adapter.reserved ns node
    | .lit .. | .lengthVar .. => true
    | .typed x _ | .block x | .paren x | .access x .. => go x.val
    | .app f x => go f.val && go x.val
    | .binop x op y => go (operatorApp x op y)
    | .vector xs | .tuple xs => xs.all fun x => go x.val
    | .ite c x y => go c.val && go x.val && go y.val
    | .lambda ps body =>
      let names := ps.filterMap fun pat => (simple pat).map (fun x => x.1.val)
      numericNamesOK ns fuel (names ++ locals) body.val
    | .letIn b body => (bindingRhs b).any fun (x, rhs) =>
      go rhs.val && numericNamesOK ns fuel (x.val :: locals) body.val
    | _ => false

def Prepared.numericDispatch (p : Prepared t) : Adapter (Numeric.Adapter.rules t p.types) p.types :=
  fun r i =>
    let hooks := p.numeric.val r i
    { hooks with plan := fun target s d => do
        let proposal ← hooks.plan target s d
        if let .value (.plain _ b) := d.val then
          unless (bindingRhs b).any (fun (_, rhs) =>
              numericNamesOK s.visible (4 * d.span.stop.offset + 1) [] rhs.val) do
            return reject d.span "overload or unsupported syntax in a symbolic numeric definition"
        return proposal }

/-- Only a backend head applied to its declared formals may be left as a
library printer obligation. Pure Lem replacements go to the equation checker. -/
def foreignHead? (xs : List String) : Surface.ExprNode → Option String
  | .backend text => if xs.isEmpty then some text else none
  | .paren e => foreignHead? xs e.val
  | .app f ⟨_, .ident ⟨x, []⟩⟩ =>
    if xs.contains x.val then foreignHead? (xs.erase x.val) f.val else none
  | _ => none

def libraryPrinter (xs : List Surface.Name) (rhs : Surface.TermRep) : Bool :=
  let head := match rhs with
    | .operator _ x => if xs.isEmpty then some x else none
    | .replacement e => foreignHead? (xs.map (fun (x : Surface.Name) => x.val)) e.val
    | _ => none
  head.any fun x => !(["o", "K", "combin$C"].contains x ||
    (Directives.Linker.OrderingTokens.recognize x).isSome ||
    [Surface.Target.hol, .isabelle].any fun t =>
      Directives.Linker.Examples.isIdentity t x ||
      Directives.Linker.BooleanTokens.negation t == some x ||
      (Directives.Linker.BooleanTokens.connective t x).isSome)

/-- A protected qualified head can only be introduced as its exact opaque
type. The default model of an unallocated head is never a source import. -/
def allowedType (size : Option Width) (owner : Key) (x : Surface.TypeDef) : Bool :=
  match (fixed ++ widthHeads size).find? (fun c => c.modulePath == owner && c.name == x.name.val) with
  | none => !(x.body matches .opaque) && !(owner == ["Machine_word"] && (declaredWidth? x.name.val).isSome)
  | some c => (x.body matches .opaque) && x.nameSection.isNone &&
    (Datatype.Source.profile x.params).head owner x.name.val == c

/-- Check the canonical subject across different printer policies and
typed replacements, including when a later site uses an ASCII alias. -/
def protectSites {r D} (hooks : Hooks (some r) D) : Hooks (some r) D :=
  { hooks with plan := fun target s d =>
      if let .directive (.termRep _ .function id ..) := d.val then
        if let .ok k := s.visible.resolve d.span (components id) then
          let previous := k.val.dropLast ++ ["target_rep " ++ k.val.getLastD ""]
          if active target d.val &&
              (Classes.Adapter.hasMetadata previous s.visible || Directives.Linker.locked target s.visible id k.val) then
            some (reject d.span "duplicate target representation")
          else hooks.plan target s d
        else hooks.plan target s d
      else hooks.plan target s d }

def Prepared.libraryDispatch (p : Prepared t) : Adapter (Library.Adapter.rules t p.types) p.types :=
  fun r i =>
    let hooks := p.library.val r i
    { hooks with plan := fun target s d => do
        if let .types ds := d.val then
          if let some x := ds.find? (fun x => !allowedType p.size s.path x) then
            return reject x.name.span "unknown opaque type or invalid library type declaration"
        let proposal ← hooks.plan target s d
        if let .directive (.termRep _ .function id xs rhs) := d.val then
          let e ← Library.Adapter.representation? s id
          guard (p.numbers.printer e.key).isNone
          let printer : Bool := match e with
            | .boolean _ => false
            | .scalar (.fromNumeral _) => Library.Adapter.numeralPrinter target s d e
            | _ => libraryPrinter xs rhs
          guard printer
          if let some rep := Library.Lists.scalarPrinter? target e.key then
            unless components id == [e.name] && rep.accepts (xs.map (·.val)) rhs do
              return reject d.span "unexpected string backend representation"
          unless Directives.Linker.formalsOK s.visible (xs.map Directives.variablePattern) do
            return reject d.span "invalid library representation formals"
        return proposal }

/-- A foreign printer is a site in a concrete policy with the original
subject in the preceding frame. None of these sites changes that frame. -/
def Prepared.Printer (a : Prepared t) (w : Frame) (s : Scope) (d : Surface.Decl) (p : Publication) : Prop :=
  Library.Adapter.Declaration t a.types w s d p w ∨ Library.Lists.Records t w s d.val p ∨
    a.wordRules.declaration w s d p w ∨ Library.Basic.Declaration t w s d.val p w ∨
    (Library.Structural.rules t).declaration w s d p w ∨ Library.Numbers.Sites.Records a.numbers w s d.val p ∨
    Library.Collections.Declaration a.collections t w s d p w

/-- These sites retain the original text. Their backend meaning requires
independent validation before using it in place of a compiled Core symbol. -/
def foreignSite : Job → Bool
  | .install _ ⟨_, .backendModules ..⟩ _ => true
  | .install _ ⟨_, .directive (.termRep ..)⟩ p
  | .install _ ⟨_, .directive (.typeRep ..)⟩ p
  | .install _ ⟨_, .directive (.sorts ..)⟩ p => !p.metadata.isEmpty
  | _ => false

def Prepared.printerRules (p : Prepared t) :=
  (Library.Numbers.Sites.rules p.numbers).union ((Library.Basic.rules t).union (Library.Structural.rules t) rfl) rfl

def Prepared.catalogues (p : Prepared t) :=
  (p.printerRules.union p.wordRules p.selected.symm).union (Library.Collections.rules p.collections t) rfl

/-- External catalogues own neither value bindings nor expression nodes.
This presentation keeps those judgments stable as catalogues grow. -/
abbrev Prepared.externalRules (p : Prepared t) : Rules :=
  { p.catalogues with
    expression := p.numbers.rules.expression
    step := p.numbers.rules.step
    declarationStep := fun _ _ _ _ _ _ => False
    declaration w s d pub v :=
      if d.val matches .value .. then False else p.catalogues.declaration w s d pub v }

end Silmaril.Logic.Lem.Standard
