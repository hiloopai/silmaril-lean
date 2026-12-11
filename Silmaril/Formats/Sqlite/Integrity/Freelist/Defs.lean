module

public import Silmaril.Formats.Sqlite.Integrity.Ownership.Defs

/-! # Freelist evidence from the landed SQLite file parser

This module is the shared freelist seam for integrity and VACUUM work. It does
not traverse freelist pages independently. All freelist evidence comes from the
landed bounded reader `File.freelist?`; the resulting pages are exposed as the
existing `Ownership.FreelistClaim` so callers can compose them with tree and
overflow claims and then use `Ownership.scan`/`Ownership.classify`.

The executable API keeps three outcomes separate:

* parsed freelist evidence (`Evidence` / `claimOfBytes?`);
* bounded reader refusal (`Refusal.image` or `Refusal.freelist`);
* diagnosed ownership corruption after the caller supplies the other page-role
  claims (`CheckStatus.corrupt`).

A freelist reader refusal is not reclassified as corruption here. It means the
bounded reader did not produce freelist evidence (for example bad links, cycles
or a header count mismatch). Corruption diagnostics are reserved for concrete
claim conflicts or omissions reported by the ownership checker.

Namespace seam: shared freelist evidence lives here and shared page-role
exactness remains in `Integrity.Ownership`. Other readers should either expose
`File.Image`/page bytes only, or adapt their local traversal into
`Ownership.TreeClaim`/`Ownership.ChainClaim`/`Ownership.FreelistClaim`. This
module intentionally introduces no second page-role lattice.

Exactness context: `Ownership.classify` covers every unreserved page in
`1..pageCount`, including the schema root and any index/overflow pages the
caller claims, while excluding reserved lock-byte and pointer-map pages. A
VACUUM leaf-only adapter that accounts only non-schema live roots plus the
freelist has a narrower local accounting statement; it should either include
schema/index/overflow claims before using the exactness functions here, or keep
that root-only accounting as a caller-side adapter rather than a replacement
page-role rule. -/
@[expose] public section
namespace Silmaril.Formats.Sqlite.Integrity.Freelist

open Silmaril.Formats Silmaril.Formats.Sqlite
open Silmaril.Formats.Sqlite.Integrity

/-- Freelist evidence produced by the landed bounded reader. -/
structure Evidence where
  image : File.Image
  freelist : File.Freelist
  parsed : File.freelist? image = some freelist

namespace Evidence

/-- Freelist trunk pages in reader order. -/
def trunks (e : Evidence) : List Nat := e.freelist.trunks

/-- Freelist leaf pages listed by the trunks. -/
def leaves (e : Evidence) : List Nat := e.freelist.leaves

/-- The existing ownership claim corresponding to the parsed freelist. -/
def claim (e : Evidence) : Ownership.FreelistClaim := Ownership.FreelistClaim.ofFile e.freelist

/-- Role-tagged ownership entries for the parsed freelist alone. -/
def entries (e : Evidence) : List Ownership.Claim :=
  ({ trees := [], chains := [], freelist := e.claim } : Ownership.Claims).entries

/-- Claims that combine caller-supplied tree/overflow evidence with this
freelist evidence. The caller owns tree and overflow traversal; this module
only supplies the freelist claim. -/
def claimsWith (e : Evidence) (trees : List Ownership.TreeClaim)
    (chains : List Ownership.ChainClaim) : Ownership.Claims :=
  { trees, chains, freelist := e.claim }

/-- Convenience adapter for leaf-only callers whose root pages have no extra
b-tree pages and whose payloads do not spill to overflow chains. This still
feeds the global ownership checker, so `roots` must include every non-freelist
unreserved page that should be owned in the exactness context (including page 1
when checking whole-file ownership). -/
def claimsWithLeafRoots (e : Evidence) (roots : List Nat) : Ownership.Claims :=
  e.claimsWith (roots.map fun root => ⟨root, []⟩) []

end Evidence

/-- Why byte-level freelist admission did not produce evidence. -/
inductive Refusal where
  /-- `File.parse?` refused the database image. -/
  | image
  /-- `File.parse?` accepted the image, but `File.freelist?` refused the
  freelist chain/count evidence. -/
  | freelist
  deriving DecidableEq, Repr

/-- Freelist admission from an already parsed database image. -/
def admitImage (image : File.Image) : Except Refusal Evidence :=
  match h : File.freelist? image with
  | some freelist => .ok ⟨image, freelist, h⟩
  | none => .error .freelist

/-- Freelist admission from database bytes. -/
def admitBytes (source : Bytes) : Except Refusal Evidence :=
  match File.parse? source with
  | some image => admitImage image
  | none => .error .image

/-- Executable claim extraction for callers that only need the ownership claim. -/
def claimOfImage? (image : File.Image) : Option Ownership.FreelistClaim :=
  (File.freelist? image).map Ownership.FreelistClaim.ofFile

/-- Executable claim extraction from bytes. -/
def claimOfBytes? (source : Bytes) : Option Ownership.FreelistClaim :=
  (File.parse? source).bind claimOfImage?

/-- A concrete ownership-validation status for a parsed freelist plus
caller-supplied non-freelist claims. -/
inductive CheckStatus where
  /-- Freelist evidence exists and the complete claims are owned. -/
  | valid
  /-- The bounded image/freelist reader refused evidence. -/
  | refused (why : Refusal)
  /-- Ownership was exact, but the ownership classifier still cannot claim the
  SQLite checks are complete (currently pointer-map entries in auto-vacuum
  files). -/
  | unsupported (gap : Ownership.Gap)
  /-- The ownership scan reported concrete claim conflicts or omissions. -/
  | corrupt (diagnostics : List Ownership.Diagnostic)
  deriving DecidableEq, Repr

/-- Validate caller-supplied tree/overflow claims with freelist evidence from a
parsed image. This uses `Ownership.classify`; it does not traverse trees,
overflow chains or freelist pages itself. -/
def checkImage (image : File.Image) (trees : List Ownership.TreeClaim)
    (chains : List Ownership.ChainClaim) : CheckStatus :=
  match File.freelist? image with
  | none => .refused .freelist
  | some freelist =>
    let claims : Ownership.Claims := { trees, chains, freelist := Ownership.FreelistClaim.ofFile freelist }
    match Ownership.classify (Ownership.Frame.ofImage image) claims with
    | .owned => .valid
    | .unsupported gap => .unsupported gap
    | .invalid diagnostics => .corrupt diagnostics

/-- Whole-file ownership validation for leaf-root callers. See
`Evidence.claimsWithLeafRoots` for the exactness context: this is not merely a
non-schema root accounting check. -/
def checkImageLeafRoots (image : File.Image) (roots : List Nat) : CheckStatus :=
  checkImage image (roots.map fun root => ⟨root, []⟩) []

/-- Validate caller-supplied tree/overflow claims with freelist evidence read
from bytes. -/
def checkBytes (source : Bytes) (trees : List Ownership.TreeClaim)
    (chains : List Ownership.ChainClaim) : CheckStatus :=
  match File.parse? source with
  | none => .refused .image
  | some image => checkImage image trees chains

/-- Whole-file ownership validation for leaf-root callers, reading the image
and freelist from bytes. -/
def checkBytesLeafRoots (source : Bytes) (roots : List Nat) : CheckStatus :=
  match File.parse? source with
  | none => .refused .image
  | some image => checkImageLeafRoots image roots

end Silmaril.Formats.Sqlite.Integrity.Freelist
