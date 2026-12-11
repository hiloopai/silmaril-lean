module

public import Silmaril.Elf.Link.Storeld.Admission.Defs
public import Silmaril.Elf.Link.Storeld.Preflight.ExampleDefs

/-!
# Admission of the STORELD1 fixture: inputs

The three-image fixture of `Preflight.Example` (`leafFile`, `counterFile`, `rootFile`) on its
filesystem, pinned to the root's SHA-256 digest, with two small logs:

* Kairos: four entries, the first binding the root to the claim `claimCid`, checked in epoch 3;
  the store pins the landmark `[0, 2)`, retires epoch 1 and requires `claimCid`.
* Chronos: three entries cleared by `policyId` for `[1000, 2000)`; the store pins the tree head
  `[0, 3)` issued at 1100, accepts landmarks up to 600 old and revokes `[10, 20)`.

Claim, proof and policy identifiers are SHA-256 digests of the ASCII labels quoted in their
comments. Landmark hashes and proofs are constants here; `Admission.Example` checks them
against `Mtc.subtreeHash`, `Mtc.inclusionProof` and `Mtc.subtreeProof` by evaluation.
-/

@[expose] public section
set_option autoImplicit false

namespace Silmaril.Elf.Link.Storeld.Admission.Example

open Silmaril.Formats
open Silmaril.Elf.Link.Storeld.Example (rootDigest counterDigest leafDigest rootImage)
open Silmaril.Elf.Link.Storeld.SysLoader.Example (filesystem)

/-- A digest written as one big-endian hexadecimal number. -/
def hex (value : Nat) : Mtc.Digest := Mtc.Digest.ofBytes (Mtc.putLE 32 value).reverse

/-- SHA-256 of `storeld example: root returns 7`. -/
def claimCid : Mtc.Digest :=
  hex 0x8b78faf85cf18870758ebf24e7663b0e4e925b0aa8adc38251cf475a1c9a5c84

/-- SHA-256 of `storeld example: library well-formed`. -/
def libraryClaimCid : Mtc.Digest :=
  hex 0x63060efd53b9b19b6b50bee868d7792a52a7ddf6dd214d35ea8d01e13ee99f8f

/-- SHA-256 of `storeld example: proof 0`, …, `storeld example: proof 3`. -/
def proofCids : List Mtc.Digest :=
  [hex 0xbcb76593f34f7918f3bd04743484a93749079fcb05bc561f7178e49191f90fa5,
   hex 0x80d9408fc29e1ed8133961294a262b280a4ea74ff670184705b012732b1b6354,
   hex 0xe254377545cfeaec1923c0790837708d4a69dda57935e558e7d85084b7da2ec6,
   hex 0x6f1b5ada2788f06145e4e68d295d2fe4f691e421fc8d3ba11dff058f67ca35a1]

def proofCid (i : Nat) : Mtc.Digest := proofCids[i]?.getD (hex 0)

/-- SHA-256 of `storeld example: production policy`. -/
def policyId : Mtc.Digest :=
  hex 0xa8e70c77bd397fb64026d8ad44e2736744a8e1c3ca0e1744e904383a23b6db9c

/-! ## Kairos -/

def kairosEntry : Kairos.Entry := ⟨rootDigest, claimCid, proofCid 0, 3⟩

def kairosLog : List Kairos.Entry :=
  [kairosEntry, ⟨counterDigest, libraryClaimCid, proofCid 1, 2⟩,
   ⟨leafDigest, libraryClaimCid, proofCid 2, 2⟩, ⟨rootDigest, claimCid, proofCid 3, 1⟩]

def kairosLandmark : Kairos.Landmark :=
  ⟨⟨0, 2⟩, hex 0xa7b4692f56bf98954430490335e145aae6e082d492bd10dc933937ee396df546⟩

/-- `[0, 4)`, which `[0, 2)` coalesces into. -/
def kairosCoalesced : Kairos.Landmark :=
  ⟨⟨0, 4⟩, hex 0x0874a2f15ed2cae2a11f60b5785130d5fcedcbe5f1ba31677d69c21760fa30d4⟩

def kairosStore : Kairos.TrustStore := ⟨[kairosLandmark], [1], some claimCid⟩

/-- Entry 0 under landmark 0: its sibling is the leaf hash of entry 1. -/
def kairosWitness : Kairos.Witness :=
  ⟨0, 0, kairosEntry, [hex 0x61fa3db71acf3e5b715361b7e1df3daf2cae4d5e19c4c28af7d9f73e1fb6df70]⟩

/-- The containment proof of `[0, 2)` in `[0, 4)`: the hash of `[2, 4)`. -/
def coalesceProof : List Mtc.Digest :=
  [hex 0xc1a23f48356d39f2f966ed6c76b084c0fe0d24aed6de9124142be851104a4227]

def kairosStoreCoalesced : Kairos.TrustStore := ⟨[kairosLandmark, kairosCoalesced], [1], some claimCid⟩

/-! ## Chronos -/

def chronosEntry : Chronos.Entry := ⟨rootDigest, policyId, 1000, 2000⟩

def chronosLog : List Chronos.Entry :=
  [chronosEntry, ⟨counterDigest, policyId, 1000, 2000⟩, ⟨leafDigest, policyId, 1000, 2000⟩]

def chronosLandmark : Chronos.Landmark :=
  ⟨⟨0, 3⟩, hex 0x00e52cb82c4d38b3f3f56d90e4fc3c742e0759849ddb4dc3689238b095e53ae0, 1100⟩

def chronosStore : Chronos.TrustStore := ⟨[chronosLandmark], 0, [⟨10, 20⟩], 600, some policyId⟩

/-- Entry 0 under the tree head: the leaf hashes of entries 1 and 2. -/
def chronosWitness : Chronos.Witness :=
  ⟨0, 0, chronosEntry,
    [hex 0x248a72891beacff5cddb76747302009e1dbe35f7738c995d9dc5c660183a8268,
     hex 0xa40e45dabaec6e8ba677d5387d9e2f56fe1415a895728239ba5b7387d0d227a1]⟩

def now : Nat := 1500

/-! ## The admission -/

/-- `Admission.check` on the fixture, with SHA-256 for the files and both logs. -/
abbrev admit (kairosStore : Kairos.TrustStore) (kairosWitness : Kairos.Witness)
    (chronosStore : Chronos.TrustStore) (now : Nat) (chronosWitness : Chronos.Witness) :=
  check SysLoader.sha256 filesystem rootImage.name (some rootDigest) Mtc.sha256Hash kairosStore
    kairosWitness chronosStore now chronosWitness

end Silmaril.Elf.Link.Storeld.Admission.Example
