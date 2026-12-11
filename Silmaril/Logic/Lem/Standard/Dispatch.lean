module

public import Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Classes.Adapter.Dispatch
public import Silmaril.Logic.Lem.Directives.Linker.Field.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Fallback.Defs
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Directives.Linker.BooleanTokens
public import Silmaril.Logic.Lem.Directives.Linker.OrderingTokens.Defs
public import Silmaril.Logic.Lem.Indreln.Compile.Symbols
public import Silmaril.Logic.Lem.Library.Basic.Defs
public import Silmaril.Logic.Lem.Library.Lists.Defs
public import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
public import Silmaril.Logic.Lem.Library.Structural.Adapter
public import Silmaril.Logic.Lem.Library.Structural.Logical
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Defs
public import Silmaril.Logic.Lem.Elaboration.Unavailable.Inactive
public import Silmaril.Logic.Lem.Library.Collections.Catalog.Executable
public import Silmaril.Logic.Lem.Library.Collections.Unavailable.Extrema
public import Silmaril.Logic.Lem.Numeric.Adapter.Constrained.Import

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
      propose w hr hd := k.propose w hr (hd.trans h.symm)
      installKeys w hr hd := k.installKeys w hr (hd.trans h.symm)
      expressionGroup w hr hd := k.expressionGroup w hr (hd.trans h.symm)
      expressionKeys w hr hd := k.expressionKeys w hr (hd.trans h.symm)
      expression w hr hd := k.expression w hr (hd.trans h.symm) }
  ⟨g, by cases h; rfl⟩

/-- The scalar symbol map reduces in both the installer and the
expression hook even when carrier equality is extensional. -/
def scalarAdapter {base D : TypeModel} (h : Library.Scalar.types base = D) :
    {g : Adapter (Library.Adapter.rules t base) D //
      g = cast (congrArg (Adapter (Library.Adapter.rules t base)) h) (Library.Adapter.adapter t base)} :=
  let g : Adapter (Library.Adapter.rules t base) D := fun _ i =>
    Library.Adapter.hooksUsing i.rules h (fun _ hr hd => Library.Adapter.importsAt h i hr hd)
  ⟨g, by cases h; rfl⟩

def Prepared.library (p : Prepared t) :
    {a : Adapter (Library.Adapter.rules t p.types) p.types // a = Library.Adapter.adapterAt t p.scalars} :=
  scalarAdapter p.scalars.eq_types

/-- HOL4 leaves signed division at zero unspecified. Pin one admissible
completion, with quotient zero and remainder equal to the dividend. -/
def holNumbers := Library.Numbers.Profile.hol (fun _ => 0) id

/-- Move only the value. The canonical key and scheme still reduce
without normalizing the whole type interpretation. -/
def numberAt {D E : TypeModel} (h : D = E) (e : Library.Numbers.Op D) : Library.Numbers.Op E :=
  let v := cast (congrArg (fun T => @Val 0 T Fin.elim0 e.ty) h) e.value
  let obs : Observation ⟨0, e.ty⟩ (Library.Numbers.atEnv v) :=
    Observation.transport h (by cases h; rfl) e.known.observation
  @Library.Numbers.Op.mk E e.owner e.name e.ty v ⟨obs⟩

theorem numberAt_eq {D E : TypeModel} (h : D = E) (e : Library.Numbers.Op D) :
    numberAt h e = cast (congrArg Library.Numbers.Op h) e := by
  cases h; rcases e with @⟨owner, name, ty, v, ⟨obs⟩⟩; cases obs <;> rfl

/-- Use the published operation lists. Allocation of the opaque word heads
belongs to the datatype pass, so this catalogue makes no type proposals. -/
def Prepared.numbers (p : Prepared t) : Library.Numbers.Catalogue (Library.Numbers.Rational.types p.types) :=
  { target := t, opaqueNames := []
    operations := (match t with
      | .hol => (Library.Numbers.Rational.catalogue holNumbers (0 : Rat) p.types).operations
      | .isabelle => (Library.Numbers.Rational.catalogue .isabelle () p.types).operations
      | _ => []) ++
      List.map (numberAt (p.realTypes.trans p.rationals.eq_types.symm))
        ((p.reals?.map (fun model => (model p.types).val)).getD []) }

/-- Transport each primitive before building the runtime basis. This
keeps projections reducible even when the tables agree only extensionally. -/
def numbersAt {D E : TypeModel} (h : D = E) (c : Library.Numbers.Catalogue D) : Library.Numbers.Catalogue E :=
  ⟨c.target, c.opaqueNames, c.operations.map (numberAt h)⟩

theorem numbersAt_rules {D E : TypeModel} (h : D = E) (c : Library.Numbers.Catalogue D) :
    (numbersAt h c).rules = c.rules := by
  cases h
  have idOp : numberAt (rfl : D = D) = id := funext (numberAt_eq rfl)
  simp only [numbersAt, idOp, List.map_id]

def Prepared.numberRules (p : Prepared t) := (numbersAt p.rationals.eq_types p.numbers).rules

/-- A missing real interpretation cannot turn an external number
specification into a user definition or a type-only import. -/
def Prepared.numberAdapter (p : Prepared t) : Adapter p.numberRules p.types :=
  fun r i =>
    let hooks := (numbersAt p.rationals.eq_types p.numbers).adapter r i
    { hooks with plan := fun target s d =>
      if s.path == ["Num"] then
        match d.val with
        | .spec x .. =>
          if p.reals?.isNone && "real".toList.isPrefixOf x.val.toList &&
              (Library.Numbers.Printers.external target (s.key x.val)).isSome then
            some (reject d.span "real number operations need a mathematical interpretation")
          else hooks.plan target s d
        | .directive (.typeRep _ ⟨x, []⟩ [] rhs) =>
          if active target d.val && (Library.Numbers.Printers.typeToken target x.val).any
              (fun token => Library.Numbers.Printers.typeBody rhs.val != some token) then
            some (reject d.span "unexpected Num backend type representation")
          else hooks.plan target s d
        | _ => hooks.plan target s d
      else hooks.plan target s d }

def Prepared.wordRules (p : Prepared t) := Library.Word.rules p.backend (wordProfile p.size) p.types

def Prepared.wordAdapter (p : Prepared t) :
    {a : Adapter p.wordRules p.types // a = Library.Word.adapterAt p.backend _ p.machine} :=
  ⟨Library.Word.adapterOn p.backend p.machine.eq_types, Library.Word.adapterOn_eq p.machine.eq_types⟩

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

theorem Prepared.carriers (p : Prepared t) : Library.Collections.Carriers p.types :=
  ⟨p.sets, p.maps⟩

def Prepared.collections (p : Prepared t) : Library.Collections.Supply p.types :=
  Library.Collections.Supply.supplement (p.carriers.executable t p.results?) fun o =>
    p.collections?.bind fun m => (m.supply p.types p.carriers p.results?).val o

def Prepared.numeric (p : Prepared t) :
    {a : Adapter (Numeric.Adapter.rules t p.types) p.types // a = Numeric.Adapter.adapterAt t p.types p.vectors} :=
  ⟨Numeric.Adapter.adapterUsing p.vectors, Numeric.Adapter.adapterUsing_eq p.vectors⟩

/-- Require dictionary translation for every free overloaded reference,
even in clients of the ordinary expression adapter on its own. -/
def Prepared.numericDispatch (p : Prepared t) : Adapter (Numeric.Adapter.rules t p.types) p.types :=
  fun r i =>
    let hooks := p.numeric.val r i
    { hooks with plan := fun target s d => do
        let proposal ← hooks.plan target s d
        if let .value (.plain _ b) := d.val then
          unless (bindingRhs b).any (fun (_, rhs) =>
              !Numeric.Adapter.Constrained.uses s.visible (4 * d.span.stop.offset + 1) [] rhs.val) do
            return reject d.span "overload or unsupported syntax in a symbolic numeric definition"
        if let .directive (.termRep _ .function _ xs (.replacement e)) := d.val then
          if Numeric.Adapter.Constrained.uses s.visible (4 * d.span.stop.offset + 1) (xs.map (·.val)) e.val then
            return reject d.span "overload in a symbolic numeric representation"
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
def allowedType (size : WordSelection) (owner : Key) (x : Surface.TypeDef) : Bool :=
  match (fixed ++ widthHeads size).find? (fun c => c.modulePath == owner && c.name == x.name.val) with
  | none => !(x.body matches .opaque) && !(owner == ["Machine_word"] && (declaredWidth? x.name.val).isSome)
  | some c => (x.body matches .opaque) && x.nameSection.isNone &&
    (Datatype.Source.profile x.params).head owner x.name.val == c

/-- A certified Cmm carrier is reserved for a single opaque declaration.
On HOL it must be followed by one selected substitution. The carrier
adapter checks its typed operands in that site's actual namespace. -/
def Prepared.allowsType (p : Prepared t) (s : Scope) (ds : List Surface.TypeDef) (x : Surface.TypeDef) : Bool :=
  match Abstract.replacement? (s.key x.name.val) with
  | none => allowedType p.size s.path x
  | some (rhs, _) =>
    ds.length == 1 && (x.body matches .opaque) && x.params.isEmpty && x.nameSection.isNone &&
      s.visible.typeAt [rhs] == some (Abstract.head rhs) &&
      p.abstracts.any (fun b => b.head == Abstract.head x.name.val) &&
      (Directives.Linker.Carriers.candidates t x.name.val s.remaining.tail).length == (if t == .hol then 1 else 0)

/-- Check the canonical subject across different printer policies and
typed replacements, including when a later site uses an ASCII alias. -/
def protectSites {r D} (hooks : Hooks (some r) D) : Hooks (some r) D :=
  { hooks with plan := fun target s d =>
      if let .directive (.typeRep _ id ..) := d.val then
        if let some c := s.visible.typeAt (components id) then
          let k := c.modulePath ++ [c.name]
          let previous := (Directives.Linker.sources s.visible id k).any fun n =>
            (n matches .directive (.typeRep ..)) && active target n
          if active target d.val && (Abstract.replacement? k).isSome &&
              (target != .hol || s.path != c.modulePath || previous) then
            some (reject d.span "unexpected or repeated abstract type representation")
          else hooks.plan target s d
        else hooks.plan target s d
      else if let .directive (.termRep _ .function id ..) := d.val then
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
          if let some x := ds.find? (fun x => !p.allowsType s ds x) then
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
    Library.Collections.Declaration a.collections t w s d p w ∨
    Library.Collections.Unavailable.Extrema t w s d.val p ∨
    ∃ cs, Directives.Linker.Field.Step a.groups t w s d.val p w cs

/-- These sites retain the original text. Their backend meaning requires
independent validation before using it in place of a compiled Core symbol. -/
def foreignSite : Job → Bool
  | .install _ ⟨_, .backendModules ..⟩ _ | .install _ ⟨_, .directive (.termRep _ .field ..)⟩ _ => true
  | .install _ ⟨_, .directive (.termRep ..)⟩ p
  | .install _ ⟨_, .directive (.typeRep ..)⟩ p
  | .install _ ⟨_, .directive (.sorts ..)⟩ p => !p.metadata.isEmpty
  | _ => false

/-- A symbol requires a supplied model. The fragment's shape is independent
of the check that produced it, so inspecting its type cannot replay a link. -/
def predicateBasis {D : TypeModel} (q : Option (Predicates D)) : (T : TypeModel) → Basis T :=
  let basis := Basis.onWith (F := ⟨fun s => {_c : Indreln.Compile.Quantifier s // q.isSome}⟩)
    (fun s c => (q.get c.property).val s c.val)
    (fun s x y => (Indreln.Compile.quantifierEq s x.val y.val).map fun eq => ⟨Subtype.ext eq.down⟩)
  fun T => { basis T with
    observe := fun _ ⟨⟨op, ok⟩, eq⟩ =>
      .universal (by cases eq; cases op; exact heq_of_eq (congrFun (congrFun (q.get ok).property _) .all)) }

def predicateMap {D : TypeModel} (q : Option (Predicates D)) :
    Option (@Sugar.Full D _ (predicateBasis q D).reference) :=
  match q with
  | none => none
  | some q => some ⟨fun _ c => ⟨⟨c, rfl⟩, rfl⟩, q.property⟩

def Prepared.basicRules (p : Prepared t) :=
  { Library.Basic.rules t with basis := predicateBasis p.predicates? }

def structuralRules (t : Surface.Target) (plan : Option Datatype.Adapter.Prepared := none) :=
  (Library.Structural.rules t).union (Library.Structural.Description.rulesFor t plan) rfl

def Prepared.structural (p : Prepared t) : Adapter (structuralRules t (some p.groups)) p.types :=
  let description : Adapter (Library.Structural.Description.rulesFor t (some p.groups)) p.types :=
    match p.description? with
    | none => fun _ _ => {}
    | some op => Library.Structural.Description.adapterAtPlan t p.groups op
  (Library.Structural.adapter t p.groups).combine description rfl

def Prepared.printerRules (p : Prepared t) :=
  (Library.Numbers.Sites.rules p.numbers).union (p.basicRules.union (structuralRules t (some p.groups)) rfl) rfl

def Prepared.libraryRules (p : Prepared t) :=
  (p.printerRules.union p.wordRules p.selected.symm).union (Library.Collections.rules p.collections t) rfl

def unavailableRules (t : Surface.Target) :=
  (Directives.Linker.Fallback.rules t).union ((Unavailable.Inactive.rules t).union (Library.Collections.Unavailable.extendedRules t) rfl) rfl

def siteRules (t : Surface.Target) :=
  (Directives.Linker.Carriers.rules t).union (unavailableRules t) rfl

def Prepared.catalogues (p : Prepared t) :=
  (siteRules t).union p.libraryRules rfl

/-- External catalogues own neither plain bindings nor expression nodes.
This presentation keeps those judgments stable as catalogues grow. -/
abbrev Prepared.externalRules (p : Prepared t) : Rules :=
  { p.libraryRules with
    Note := p.catalogues.Note
    claimScheme := p.catalogues.claimScheme
    familyInputs := p.catalogues.familyInputs
    expression := p.numberRules.expression
    step := p.numberRules.step
    declarationStep := fun _ _ _ _ _ _ => False
    declaration w s d pub v :=
      if d.val matches .value (.plain ..) then False else p.catalogues.declaration w s d pub v }

/-- Imports and qualified calls share a stable boundary with structural
syntax. Only a free global or a named family can originate here. -/
def Prepared.importRules (p : Prepared t) :=
  (p.numberRules.union p.externalRules rfl).union (Numeric.Adapter.Constrained.rules t p.types) rfl

end Silmaril.Logic.Lem.Standard
