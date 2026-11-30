module

public import Silmaril.Elf.Link.C17.Defs
public import Silmaril.Cerberus.Link.Thms
public import Silmaril.Semantics.ModuleTranslation.Link.Thms
meta import Silmaril.Data.IncludeBytes
meta import Silmaril.Formats.ELF.Object
meta import Lean.Elab.Deriving.ToExpr

/-! A fixed C17/Clang ET_REL receipt. See `examples/c17-link/README.md`. -/

public section
namespace Silmaril.Proofs.Elf.Link.C17

open Silmaril.Cerberus
open Silmaril.Cerberus.Link
open Silmaril.Elf.Link.C17 (ObjectReceipt)
open Silmaril.Elf.Link.Translation (StaticPlacement staticSections)
open Silmaril.Semantics.Footprint (Resolution)
open Silmaril.Semantics.ModuleTranslation.Link
open Silmaril.Formats.ELF (Bytes ObjectFile readObject)
open Silmaril.Formats.ELF.Link (LinkedSection ResolvedRelocation resolveRelocations)
open Silmaril.X86.Linking.Relocation (accepts relocate)

-- Cabs receipts omit source locations, which the link profile does not observe.
private def specifiers (storage : List Cabs.StorageClassSpecifier)
    (result : Cabs.TypeSpecifierNode) : Cabs.Specifiers :=
  .mk storage [.mk .unknown result] [] [] []

private def prototype (name : String) : Cabs.Declarator :=
  .mk none (.function (.identifier (.mk []) ⟨.unknown, name⟩)
    (.mk [.abstract (specifiers [] .void) none] false))

private def externalDecl (name : String) : Cabs.ExternalDeclaration :=
  .decl (.base (.mk []) (specifiers [.extern] .int) [.mk .unknown (prototype name) none])

private def definition (storage : List Cabs.StorageClassSpecifier) (result : Cabs.TypeSpecifierNode)
    (name : String) (value : Cabs.Expression) : Cabs.ExternalDeclaration :=
  .func ⟨.unknown, .mk [], specifiers storage result, prototype name,
    .mk .unknown (.mk []) (.block [.mk .unknown (.mk []) (.return_ (some value))])⟩

private def integer (digits : String) : Cabs.Expression :=
  .mk .unknown (.const (.integer (digits, none)))

private def call (name : String) : Cabs.Expression :=
  .mk .unknown (.call (.mk .unknown (.ident ⟨.unknown, name⟩)) [] none)

private def callerAST : Cabs.TranslationUnit :=
  ⟨[externalDecl "provide", externalDecl "unused",
    definition [.static] .int "helper" (integer "11"),
    definition [] .int "entry" (.mk .unknown (.binary .add (call "provide") (call "helper")))]⟩

private def providerAST (result : Cabs.TypeSpecifierNode) : Cabs.TranslationUnit :=
  ⟨[definition [.static] .int "helper" (integer "22"),
    definition [] result "provide" (call "helper")]⟩

def intABI : ABI := ⟨.signed .int⟩
private def longABI : ABI := ⟨.signed .long⟩

def required : Obligation := ⟨"caller", "provide", intABI⟩

def callerView : View :=
  let helper : Definition := ⟨"caller", .internal "caller" "helper", intABI⟩
  let entry : Definition := ⟨"caller", .external "entry", intABI⟩
  ⟨["caller"], [helper, entry], [required], [entry], [], []⟩

private def providerView (abi : ABI) : View :=
  let helper : Definition := ⟨"provider", .internal "provider" "helper", intABI⟩
  let provide : Definition := ⟨"provider", .external "provide", abi⟩
  ⟨["provider"], [helper, provide], [], [provide], [], []⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def caller : TranslationUnit := ⟨"caller", callerAST, callerView, rfl⟩

def provider : TranslationUnit := ⟨"provider", providerAST .int, providerView intABI, rfl⟩

def mismatch : TranslationUnit := ⟨"provider", providerAST .long, providerView longABI, rfl⟩

def resolved : View := caller.view.merge provider.view

theorem source_link : ((caller, provider), resolved) ∈ linkUnits :=
  linkUnits_iff.mpr ⟨by decide, rfl⟩

theorem required_resolves :
    ∃ offered ∈ resolved.definitions,
      Resolution policy .staticLink required.unit offered.unit
        (keys resolved) (keys resolved) required.key ⟨required, offered⟩ :=
  Witness.resolves (left := caller.view) (right := provider.view) ⟨by decide⟩ (by decide)

theorem missing_provider (out : View) :
    ((caller.view, ⟨["empty"], [], [], [], [], []⟩), out) ∉ link :=
  fun h => (show ¬ Strong caller.view ⟨["empty"], [], [], [], [], []⟩ by decide) (link_iff.mp h).1

theorem wrong_type (out : View) : ((caller, mismatch), out) ∉ linkUnits :=
  fun h => (show ¬ Strong caller.view mismatch.view by decide) (linkUnits_iff.mp h).1

theorem competing_external_definition (out : View) :
    ((provider.view, ⟨["second"],
      [⟨"second", .external "provide", intABI⟩], [],
      [⟨"second", .external "provide", intABI⟩], [], []⟩), out) ∉ link :=
  fun h => (show ¬ Strong provider.view _ by decide) (link_iff.mp h).1

theorem both_helpers :
    Key.internal "caller" "helper" ∈ (keys resolved).definitions ∧
    Key.internal "provider" "helper" ∈ (keys resolved).definitions :=
  ⟨⟨⟨"caller", .internal "caller" "helper", intABI⟩, by decide, rfl⟩,
    ⟨⟨"provider", .internal "provider" "helper", intABI⟩, by decide, rfl⟩⟩

-- Quote the small objects as literals so agreement and relocation proofs
-- work on the ASTs without re-running the byte reader in each proof.
meta section
open Lean
open Silmaril.Formats.ELF

deriving instance ToExpr for Header
deriving instance ToExpr for SectionHeader
deriving instance ToExpr for Silmaril.Formats.ELF.Symbol
deriving instance ToExpr for ObjectSection
deriving instance ToExpr for ObjectSymbol
deriving instance ToExpr for ObjectRelocation
deriving instance ToExpr for ObjectFile

elab "include_object " path:str : term => do
  let raw ← Silmaril.IncludeBytes.readRelative path.getString
  let bytes := raw.data.map UInt8.toBitVec
  let some object := readObject bytes | throwError "invalid ET_REL fixture {path.getString}"
  return mkApp4 (mkConst ``Prod.mk [0, 0]) (toTypeExpr Bytes) (toTypeExpr ObjectFile)
    (toExpr bytes) (toExpr object)

end

private def callerObject : Bytes × ObjectFile :=
  include_object "../../../../../examples/c17-link/caller.o"

private def providerObject : Bytes × ObjectFile :=
  include_object "../../../../../examples/c17-link/provider.o"

def callerReceipt : ObjectReceipt caller where
  bytes := callerObject.1
  object := callerObject.2
  parsed := by
    change readObject callerObject.1 = some callerObject.2
    decide +kernel
  agrees := by decide +kernel

def providerReceipt : ObjectReceipt provider where
  bytes := providerObject.1
  object := providerObject.2
  parsed := by
    change readObject providerObject.1 = some providerObject.2
    decide +kernel
  agrees := by decide +kernel

/-- The ELF symbol inventory alone cannot distinguish the two C result types. -/
theorem same_object_symbol_shape : Silmaril.Elf.Link.C17.Agrees mismatch.view providerReceipt.object :=
  by decide +kernel

def placement : StaticPlacement := ⟨[⟨⟨0, 2⟩, 0x1000⟩, ⟨⟨1, 2⟩, 0x1040⟩], []⟩

def sections : List LinkedSection :=
  let callerText := (callerReceipt.object.sections[2]?.map (·.data)).getD #[]
  let providerText := (providerReceipt.object.sections[2]?.map (·.data)).getD #[]
  [⟨⟨0, 2⟩, 0x1000, 6, 0x3b,
    (callerText.toList.take 9 ++ [0x33, 0, 0, 0] ++ callerText.toList.drop 13).toArray⟩,
    ⟨⟨1, 2⟩, 0x1040, 6, 0x1b, providerText⟩]

/-- The explicit placement resolves the caller's sole relocation to the
external provider entry. The two local helpers remain in their own objects. -/
theorem external_relocation :
    resolveRelocations [callerReceipt.object, providerReceipt.object] placement.layout [] =
      some ([⟨⟨0, 2⟩, 9, 0x1009, 0x1040, 4, -4⟩] : List ResolvedRelocation) := by decide +kernel

theorem object_link :
    ((callerReceipt.object, providerReceipt.object), sections) ∈
      staticSections accepts relocate placement := by
  change Silmaril.Formats.ELF.Link.link accepts relocate [callerReceipt.object, providerReceipt.object]
    placement.layout [] = some sections
  decide +kernel

/-- The admitted translations are the two pinned compilation associations. -/
def inputTranslation {source : TranslationUnit} (receipt : ObjectReceipt source) :
    SetRel TranslationUnit ObjectFile :=
  {p | p.1 = source ∧ p.2 = receipt.object}

def outputTranslation : SetRel View (List LinkedSection) := {p | p.1 = resolved ∧ p.2 = sections}

theorem forth :
    Forth linkUnits (staticSections accepts relocate placement) (inputTranslation callerReceipt)
      (inputTranslation providerReceipt) outputTranslation := by
  rintro ⟨left, right⟩ ⟨leftObj, rightObj⟩ out h ⟨⟨hl, hlo⟩, ⟨hr, hro⟩⟩
  change left = caller at hl
  change right = provider at hr
  change leftObj = callerReceipt.object at hlo
  change rightObj = providerReceipt.object at hro
  subst left right leftObj rightObj
  exact ⟨sections, object_link, (linkUnits_iff.mp h).2, rfl⟩

theorem lifts :
    Lifts linkUnits (staticSections accepts relocate placement) (inputTranslation callerReceipt)
      (inputTranslation providerReceipt) outputTranslation := by
  apply lifts_iff.mpr
  rintro ⟨left, right⟩ ⟨leftObj, rightObj⟩ out ⟨hl, hlo⟩ ⟨hr, hro⟩ h
  change left = caller at hl
  change right = provider at hr
  change leftObj = callerReceipt.object at hlo
  change rightObj = providerReceipt.object at hro
  subst left right leftObj rightObj
  exact ⟨resolved, source_link, rfl, Option.eq_some_unique h object_link⟩

end Silmaril.Proofs.Elf.Link.C17
