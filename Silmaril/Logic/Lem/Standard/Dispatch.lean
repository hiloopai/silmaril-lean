module

public import Silmaril.Logic.Lem.Standard.Carriers
public import Silmaril.Logic.Lem.Directives.Linker.Hooks
public import Silmaril.Logic.Lem.Directives.Linker.Combinators
public import Silmaril.Logic.Lem.Library.Adapter.Defs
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

def Prepared.numeric (p : Prepared t) :
    {a : Adapter (Numeric.Adapter.rules t p.types) p.types // a = Numeric.Adapter.adapterAt t p.types p.vectors} :=
  atCarriers (Numeric.Adapter.adapter t p.types) p.vectors

/-- Only a backend head applied to its declared formals may be left as a
library printer obligation. Pure Lem replacements go to the equation checker. -/
def foreignHead? (xs : List Surface.Name) : Surface.ExprNode → Option String
  | .backend text => some text
  | .paren e | .typed e _ => foreignHead? xs e.val
  | .app f ⟨_, .ident arg⟩ =>
    if xs.any (fun x => components arg == [x.val]) then foreignHead? xs f.val else none
  | _ => none

def libraryPrinter (target : Surface.Target) (xs : List Surface.Name) (rhs : Surface.TermRep) : Bool :=
  let head := match rhs with
    | .operator _ x => if xs.isEmpty then some x else none
    | .replacement e => foreignHead? xs e.val
    | _ => none
  head.any fun x => !(Directives.Linker.Examples.isIdentity target x || x == "o" ||
    (target == .hol && (x == "K" || x == "combin$C")))

/-- An active library replacement cannot bypass a previous typed replacement
or vice versa. The checker's install hook also compares the publication. -/
def Prepared.libraryDispatch (p : Prepared t) : Adapter (Library.Adapter.rules t p.types) p.types :=
  fun r i =>
    let hooks := p.library.val r i
    { hooks with plan := fun target s d => do
        let proposal ← hooks.plan target s d
        if let .directive (.termRep _ .function id xs rhs) := d.val then
          let e ← Library.Adapter.representation? s id
          let previous := (Library.Adapter.repSite e).metadata.any fun x =>
            (s.exports.symbols.sources.lookup (s.key x)).isSome
          if previous || Directives.Linker.locked target s.visible id e.key then
            return reject d.span "duplicate target representation"
          guard (libraryPrinter target xs rhs)
        return proposal }

/-- These sites retain the original text. Their backend meaning requires
independent validation before using it in place of a compiled Core symbol. -/
def foreignSite : Job → Bool
  | .install _ ⟨_, .backendModules ..⟩ _ => true
  | .install _ ⟨_, .directive (.termRep ..)⟩ p => !p.metadata.isEmpty
  | _ => false

end Silmaril.Logic.Lem.Standard
