module

public import Silmaril.Elf.Corpus.SqliteOneByteVarint.CallGraph.Defs
public import Silmaril.Formats.Dasl.CallGraph.Refinement.Defs
public import Silmaril.X86.Decompile.Region

@[expose] public section

namespace Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin

open Silmaril.Formats.Dasl.CallGraph
open Silmaril.X86
open Silmaril.Elf.Staged.CorpusVariants.Sqlite.N3541.Default.X8664.O2.Unstripped.Libsqlite3So (F raw)

/-- Downstream code input. The ELF binding of each region is the separate `CodeAt` fact. -/
def region (window : Window) : Decompile.Region := ⟨window.va, window.code⟩

def hexDigits (address : Nat) : List Char :=
  (List.range 16).map fun i =>
    "0123456789abcdef".toList[(address / 16 ^ (15 - i)) % 16]?.getD '0'

/-- The exporter spells normalized 64-bit addresses as 16 lowercase hexadecimal digits. -/
def siteId (address : Nat) : String := String.ofList (hexDigits address)

def nodeId (address : Nat) : String := String.ofList (['v', 'a', ':'] ++ hexDigits address)

def owns (r : Decompile.Region) (site : Nat) : Bool :=
  r.base ≤ site && site < r.base + r.bytes.length

def owner? (site : Nat) : Option Window :=
  if owns (region .caller) site then some .caller
  else if owns (region .callee) site then some .callee
  else none

/-- `CallTrace` has already subtracted the common bias in 64-bit arithmetic.
Caller ownership comes from the windows, and target identity comes from successor RIP. -/
def project (call : CallEvent) : Event :=
  ⟨((owner? call.site).map (fun w => nodeId (region w).base)).getD "outside-window",
    siteId call.site, .call, some (nodeId call.target)⟩

def modelId : String := "open9-retired-near-call-common-bias/v1"
def scopeId : String := "sqlite-btree-parse-cell-no-payload-one-byte-first-return/v1"

def artifactSha256 : String := "fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8"

/-- The external whole-file digest check is the premise needed to use generic `Refines`. -/
def ArtifactDigestMatches : Prop := artifactDigest raw = artifactSha256

/-- The admissions of the existing Open9 prefix theorem, with the exact included file. -/
noncomputable def model : CallModel CallEvent where
  modelId := modelId
  scopeId := scopeId
  admits artifact calls := artifact = raw ∧
    ∃ (bias : Word) (entry reached : MState) (byte : Byte),
      Placement F bias.toNat ∧ Link.ElfBind.RoLoaded F bias entry.memory ∧
        Entry bias entry byte ∧ CallTrace bias entry entry calls reached
  inScope _ call := (owner? call.site).isSome
  project := project

def theoremGraph : Graph where
  provenance := ⟨artifactSha256, modelId, scopeId⟩
  nodes := [node .callee, node .caller]
  sites :=
    let event := project expectedCall
    [⟨event.caller, event.site, event.kind, .finite, event.target.toList⟩]
where
  node (window : Window) : Node := ⟨nodeId (region window).base, window.symbolName⟩

end Silmaril.Elf.Corpus.SqliteOneByteVarint.DaslJoin
