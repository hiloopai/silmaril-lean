module

public import Silmaril.Machine.Link.Contract.Defs

/-! Total contracts at the placements of a static link. -/

@[expose] public section
namespace Silmaril.Machine.Link.Total

open Silmaril.Formats.ELF (Header NameBytes)
open Silmaril.Formats.ELF.Link (Layout AbsoluteSymbols Relocator)
open Contract (Image Extends WellPlaced)
open Silmaril.Machine.Link.Unit (TU Entry Placement Valuation)

universe u
variable {Tag : Type} {Spec : Type u}

/-- Interpretation of a total call contract in a common machine image. -/
structure Logic (Spec : Type u) where
  Returns : Nat → Spec → Image → Prop
  Sub : Spec → Spec → Prop
  sub : ∀ {a offered required ctx}, Sub offered required →
    Returns a offered ctx → Returns a required ctx

/-- One successful ABI-checked static link, retaining its resolution inputs. -/
structure Linked [DecidableEq Tag] (accepts : Header → Bool) (relocate : Relocator)
    (policy : Abi.Policy Tag) (units : List (TU Tag Spec)) where
  layout : Layout
  absolute : AbsoluteSymbols
  image : Image
  linked : Unit.linkUnits accepts relocate policy units layout absolute = some image

variable [DecidableEq Tag] {accepts : Header → Bool} {relocate : Relocator}
  {policy : Abi.Policy Tag} {units : List (TU Tag Spec)}

def Linked.address (link : Linked accepts relocate policy units) : Valuation :=
  Unit.globalValuation (units.map TU.object) link.layout link.absolute

def Linked.sections (link : Linked accepts relocate policy units) (slot : Nat) : Image :=
  link.image.filter (·.key.object == slot)

/-- A body proof uses its actual relocated sections inside the common context
and can assume total returns at the addresses of its declared imports. -/
def _root_.Silmaril.Machine.Link.Unit.TU.TotalAt (unit : TU Tag Spec) (L : Logic Spec)
    (relocate : Relocator) (slot : Nat) (p : Placement) (σ : Valuation)
    (sections ctx : Image) : Prop :=
  WellPlaced unit.object p → unit.image slot p σ relocate = some sections → Extends sections ctx →
  (∀ i ∈ unit.imports, ∀ a, σ i.name = some a → L.Returns a i.spec ctx) →
  ∀ e ∈ unit.exports, ∀ a, unit.exportAddr p e.name = some a → L.Returns a e.spec ctx

/-- The per-unit proof obligations at a particular deployment. A uniform unit
proof can establish these at every admissible placement and context. -/
def Linked.Local (link : Linked accepts relocate policy units) (L : Logic Spec)
    (ctx : Image) : Prop :=
  ∀ (slot : Nat) (unit : TU Tag Spec), units[slot]? = some unit →
    unit.TotalAt L relocate slot (Unit.restrict link.layout slot) link.address (link.sections slot) ctx

/-- Every import is valued. Internal providers have lower rank and offer a
sufficient contract. Residual imports use an explicitly named absolute symbol. -/
def Linked.Imports (link : Linked accepts relocate policy units) (L : Logic Spec)
    (rank : Nat → Nat) (external : List (Entry Tag Spec)) : Prop :=
  ∀ (slot : Nat) (unit : TU Tag Spec), units[slot]? = some unit → ∀ i ∈ unit.imports,
    ∃ a, link.address i.name = some a ∧
      ((∃ providerSlot provider, units[providerSlot]? = some provider ∧
        rank providerSlot < rank slot ∧ ∃ e ∈ provider.exports,
          e.name = i.name ∧ L.Sub e.spec i.spec) ∨
       (∃ x ∈ external, x.name = i.name ∧
          (x.name, a) ∈ link.absolute ∧ policy.accepts i.name i.tag x.tag ∧ L.Sub x.spec i.spec))

def Linked.Externals (link : Linked accepts relocate policy units) (L : Logic Spec)
    (ctx : Image) (external : List (Entry Tag Spec)) : Prop :=
  ∀ x ∈ external, ∀ a, link.address x.name = some a → L.Returns a x.spec ctx

def Linked.Exports (link : Linked accepts relocate policy units) (L : Logic Spec)
    (ctx : Image) : Prop :=
  ∀ (slot : Nat) (unit : TU Tag Spec), units[slot]? = some unit → ∀ e ∈ unit.exports, ∀ a,
    link.address e.name = some a → L.Returns a e.spec ctx

end Silmaril.Machine.Link.Total
