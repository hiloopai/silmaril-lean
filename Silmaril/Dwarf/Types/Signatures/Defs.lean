module

public import Silmaril.Dwarf.Types.Signatures.Digest
public import Silmaril.Dwarf.Types.Signatures.Stream

/-!
# Recompute DWARF 4 and 5 type-unit signatures

Use `Context.verifyCatalog` for every primary type and `Context.verifyLink` for
an individual declaration or direct reference. See the
[profile and limits](../../../../docs/ssa/dwarf/type-signatures.md).
-/

@[expose] public section
namespace Silmaril.Dwarf.Types.Signatures

/-- Start the visited list at index one with the type being described. -/
def Context.flatten (c : Context) (t : Info.Target) (fuel : Nat := 4096) :
    Result (List UInt8) :=
  emit c fuel [t] [.entry t true]

/-- Compute without trusting or comparing the type unit's advertised signature. -/
def Context.compute (c : Context) (t : Info.Target) (fuel : Nat := 4096) : Result Nat := do
  return MD5.signature c.info.endian (← c.flatten t fuel)

/-- Structural correspondence to the selected primary and the last eight MD5 octets. -/
def Primary (c : Context) (u : Info.DebugUnit) (t : Info.Target) : Prop :=
  ∃ sig n bs, u.header.kind.primary = some (sig, n) ∧
    Info.Resolved c.info.catalog u.header.id (.signature sig) t ∧
    t.owner = u ∧ t.die.pos = u.header.id.start + n ∧
    Derives c [t] [.entry t true] bs ∧ sig < 2 ^ 64 ∧
    Wire.encode c.info.endian 8 sig = (MD5.digest bs).drop 8

/-- Check one primary. Use verifyCatalog to validate the other units it may depend on. -/
def Context.verifyUnit (c : Context) (u : Info.DebugUnit) (fuel : Nat := 4096) :
    Result Info.Target := do
  let some (sig, n) := u.header.kind.primary | throw (.missing "type unit header")
  let t ← c.info.catalog.resolve u.header.id (.signature sig)
  unless t.owner = u ∧ t.die.pos = u.header.id.start + n do throw (.invalid "primary type")
  let actual ← c.compute t fuel
  if actual = sig then return t
  else throw (.mismatch "type signature")

/-- Every unit with a primary type occurs once in this input list, in catalog order. -/
def Context.typeUnits (c : Context) : List Info.DebugUnit :=
  c.info.catalog.units.filter (·.header.kind.primary.isSome)

/-- Ordered correspondence with every type unit in the selected catalog. -/
inductive Primaries (c : Context) : List Info.DebugUnit → List Info.Target → Prop
  | nil : Primaries c [] []
  | cons {u t us ts} (first : Primary c u t) (rest : Primaries c us ts) :
      Primaries c (u :: us) (t :: ts)

def Checked (c : Context) (ts : List Info.Target) : Prop :=
  (∀ u ∈ c.info.catalog.units, u.WellFormed c.profile) ∧
    c.info.catalog.linked ∧ Primaries c c.typeUnits ts

/-- Check unit structure and all reference destinations, then recompute every primary hash.
An empty catalog yields an empty list, never a successful type link. -/
def Context.verifyCatalog (c : Context) (fuel : Nat := 4096) : Result (List Info.Target) := do
  unless ∀ u ∈ c.info.catalog.units, u.check c.profile = true do throw (.invalid "unit")
  c.info.catalog.checkLinks
  c.typeUnits.mapM (fun u => c.verifyUnit u fuel)

/-- Bind a direct or redirected reference to an original target with a checked signature. -/
def Context.verifyLink (c : Context) (src : Info.UnitId) (ref : Info.Reference)
    (fuel : Nat := 4096) : Result Info.Target := do
  let ts ← c.verifyCatalog fuel
  let t ← c.resolveType src ref
  if t ∈ ts then return t
  else throw (.invalid "expected primary type")

end Silmaril.Dwarf.Types.Signatures
